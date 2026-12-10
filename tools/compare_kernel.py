#!/usr/bin/env python3
"""Kernel-level comparison of two Lean trees up to a rename map (Q27, Level 1 guarantee).

Usage:
  compare_kernel.py OLD.ndjson NEW.ndjson RENAMES.json [--roots ROOTS.txt]

OLD.ndjson / NEW.ndjson: lean4export dumps (NDJSON export format 3.x) of the same declarations in the old tree
(old names) and the new tree (new names), each with every dependency (Mathlib included).
RENAMES.json: {"exact": {"Old.Name": "New.Name", ...}, "prefix": [["Old.Prefix", "New.Prefix"], ...],
  "then": {optional second stage of the same form, applied to the result of the first},
  "proofAlias": {optional: "Mapped.Old.Aux._proof_N": "New.Aux._proof_M", ...},
  "copyAlias": {optional: "New.Copy.Name": "New.Kept.Name", ...}}.
  A name is mapped by its exact entry if there is one, else by the LONGEST prefix rule whose prefix equals the
  name or is followed by a "." in it, else unchanged. Only constant names are mapped (in declarations, `const`
  expressions, projections, inductive/constructor/recursor fields); binder names and universe parameter names
  are not mapped, and are compared after erasing hygiene suffixes (see Dump.bname).

Method: each expression, level and name is reduced to a SHA-256 digest of a canonical serialization built from
its children's digests (a Merkle hash over the export's DAG, so shared subterms cost nothing); each declaration to
a digest of all its fields (kind, mapped name, universe parameters, type, value, reducibility hints, safety, the
inductive data: numbers of parameters/indices, constructors, recursor rules, ...). The old dump's declarations are
keyed by their MAPPED names, the new dump's by their names. PASS iff the two key sets are equal and every key has
the same digest: the new environment fragment is the old one with constants renamed by the map, nothing else.

proofAlias (old dump only, after the rename map; roots.py ignores it): an auxiliary theorem `..._proof_N` that Lean
abstracted out of a proof and, when a later proof needed a term with the same type and value, reused instead of
making a new one. Where such an auxiliary sits in a module that is dropped, the new tree reuses another one (or
makes its own), and the references to it change name only. Each alias is accepted only if (a) both names are
auxiliary theorems (last component `_proof_<n>`) declared in the old dump, and (b) the two old declarations are
identical after renaming (same kind, universe parameters, type and value): the alias makes them map to the same
name, and two different declarations mapping to one name abort the comparison. An alias not verified is a FAIL.

copyAlias (new dump only; Q36 whole-tree comparison): the new tree can hold verbatim duplicates under two names
(a kept non-Target file and ym-target/, e.g. Hierarchy.orderedTube in ChallengeSpec and its copy
Continuation.orderedTube in YangMillsTarget.Continuation, or Audit.bumpTest in NoBlindTrace and Controls.bumpTest in
Controls/Support/ConstantLimit). An entry "Source.Name": "Target.Name" makes the new dump key the source declaration,
and every reference to it, by the target name. It is accepted only if (a) both names are declared in the new dump,
and (b) the two declarations are identical after the alias (kind, universe parameters, type, value and the other
fields): two different declarations mapping to one name abort the comparison. An entry whose source is not reached
by the roots is reported as unused (it changes nothing). An entry whose source is declared but whose target is not
is a FAIL: it would rename a constant without a witness.

realizedDup (optional, written by kernel-compare/tree_map.py): equation lemmas (`.eq_<n>`, `.eq_def`) that Lean
realized separately in two or more modules of a tree. An environment keeps the copy of the first module imported, so
the dumps can hold different copies. A differing declaration in this list is accepted only if it is a theorem on both
sides with the same statement (kind, universe parameters and type digest): only the proof differs, and proofs
are irrelevant to the kernel (every reference to the lemma is by name). Each accepted one is printed (REALIZED-DUP);
so are the private match splitters such a proof uses, paired across the two modules (REALIZED-DUP-AUX).

With --explain: for each differing declaration, print the first differing subterm (diagnostic).
With --roots: also require that every name in ROOTS.txt (new names, one per line) is a declaration in both.
Exit 0 on PASS, 1 on FAIL. Output: counts, then every difference (at most 50 of each kind).
"""
import hashlib
import json
import re
import sys


def H(*parts):
    h = hashlib.sha256()
    for p in parts:
        b = p.encode() if isinstance(p, str) else p
        h.update(len(b).to_bytes(8, "little"))
        h.update(b)
    return h.digest()


class Renamer:
    def __init__(self, spec):
        self.exact = {tuple(k.split(".")): tuple(v.split(".")) for k, v in spec.get("exact", {}).items()}
        self.prefix = sorted(((tuple(a.split(".")), tuple(b.split("."))) for a, b in spec.get("prefix", [])),
                             key=lambda r: -len(r[0]))
        self.used = set()
        # Optional second stage ("then": a spec of the same form), applied to the result of this stage. Used to
        # compose a later rename pass with an earlier map without editing the earlier rules.
        self.then = Renamer(spec["then"]) if "then" in spec else None

    def stage(self, comps):
        if comps in self.exact:
            self.used.add(("exact", ".".join(comps)))
            return self.exact[comps]
        for a, b in self.prefix:
            if comps[: len(a)] == a:
                self.used.add(("prefix", ".".join(a)))
                return b + comps[len(a):]
        return comps

    def __call__(self, comps):
        r = self.stage(comps)
        return self.then(r) if self.then is not None else r

    def unused(self, spec, label=""):
        out = [(label + "exact", k) for k in spec.get("exact", {}) if ("exact", k) not in self.used]
        out += [(label + "prefix", a) for a, _ in spec.get("prefix", []) if ("prefix", a) not in self.used]
        if self.then is not None:
            out += self.then.unused(spec["then"], label + "then.")
        return out


class Dump:
    """Digests of one lean4export NDJSON file."""

    def __init__(self, path, rename, keep_raw=False, alias=None):
        self.alias = {tuple(k.split(".")): tuple(v.split(".")) for k, v in (alias or {}).items()}
        self.alias_src_seen = set()   # alias sources seen as declarations (verified merged)
        self.alias_dst_seen = set()   # alias targets seen as declarations (under their own name)
        self.rename = rename
        self.raw_e, self.raw_d = ({}, {}) if keep_raw else (None, None)
        self.names = {0: ()}          # index -> tuple of components (str, or ('#', int) for numeric)
        self.levels = {0: H("zero")}  # index -> digest
        self.exprs = {}               # index -> digest
        self.decls = {}               # mapped name (str) -> (kind, digest)
        self.stmt = {}                # mapped name (str) -> digest of (kind, universe parameters, type)
        self.meta = None
        with open(path) as f:
            for line in f:
                line = line.strip()
                if line:
                    o = json.loads(line)
                    self.item(o)
                    if self.raw_e is not None:
                        if "ie" in o:
                            self.raw_e[o["ie"]] = line
                        elif "inductive" in o:
                            for part in ("types", "ctors", "recs"):
                                for d in o["inductive"][part]:
                                    self.raw_d[self.cname(d["name"])] = json.dumps(d)
                        elif not ("in" in o or "il" in o or "meta" in o):
                            d = next(iter(o.values()))
                            self.raw_d[self.cname(d["name"])] = json.dumps(d)

    # names -------------------------------------------------------------------------------------------------
    def nm(self, i):
        return self.names[i]

    def cname(self, i):
        """A constant name: mapped, as a dotted string."""
        comps = self.names[i]
        flat = tuple(c if isinstance(c, str) else f"#{c[1]}" for c in comps)
        out = self.rename(flat) if self.rename else flat
        out = self.alias.get(out, out)
        return ".".join(out)

    def bname(self, i):
        """A binder / universe-parameter name: verbatim, except that a hygiene suffix (`x._@.<module>.<hash>._hyg.N`,
        Lean's macro scopes) is erased, as `Name.eraseMacroScopes` does: the suffix names the module and a per-file
        hash, so it changes when a declaration moves to another file. Binder names do not enter the kernel's notion
        of equality at all (bound variables are de Bruijn indices); the user-visible part is still compared."""
        comps = self.names[i]
        if "_@" in comps:
            comps = comps[: comps.index("_@")]
        return ".".join(c if isinstance(c, str) else f"#{c[1]}" for c in comps)

    # items -------------------------------------------------------------------------------------------------
    def item(self, o):
        if "meta" in o:
            self.meta = o["meta"]
            return
        if "in" in o:
            if "str" in o:
                self.names[o["in"]] = self.names[o["str"]["pre"]] + (o["str"]["str"],)
            else:
                self.names[o["in"]] = self.names[o["num"]["pre"]] + (("#", o["num"]["i"]),)
            return
        if "il" in o:
            i = o["il"]
            if "succ" in o:
                self.levels[i] = H("succ", self.levels[o["succ"]])
            elif "max" in o:
                a, b = o["max"]
                self.levels[i] = H("max", self.levels[a], self.levels[b])
            elif "imax" in o:
                a, b = o["imax"]
                self.levels[i] = H("imax", self.levels[a], self.levels[b])
            elif "param" in o:
                self.levels[i] = H("param", self.bname(o["param"]))
            else:
                raise SystemExit(f"unknown level {o}")
            return
        if "ie" in o:
            self.exprs[o["ie"]] = self.expr(o)
            return
        for k in ("axiom", "def", "thm", "opaque", "quot"):
            if k in o:
                self.decl(k, o[k])
                return
        if "inductive" in o:
            ind = o["inductive"]
            for t in ind["types"]:
                self.decl("inductType", t)
            for c in ind["ctors"]:
                self.decl("ctor", c)
            for r in ind["recs"]:
                self.decl("rec", r)
            return
        raise SystemExit(f"unknown item {str(o)[:200]}")

    def expr(self, o):
        E, L = self.exprs, self.levels
        if "bvar" in o:
            return H("bvar", str(o["bvar"]))
        if "sort" in o:
            return H("sort", L[o["sort"]])
        if "const" in o:
            c = o["const"]
            return H("const", self.cname(c["name"]), *[L[u] for u in c["us"]])
        if "app" in o:
            return H("app", E[o["app"]["fn"]], E[o["app"]["arg"]])
        for k in ("lam", "forallE"):
            if k in o:
                b = o[k]
                return H(k, self.bname(b["name"]), E[b["type"]], E[b["body"]], b["binderInfo"])
        if "letE" in o:
            b = o["letE"]
            return H("letE", self.bname(b["name"]), E[b["type"]], E[b["value"]], E[b["body"]], str(b["nondep"]))
        if "proj" in o:
            b = o["proj"]
            return H("proj", self.cname(b["typeName"]), str(b["idx"]), E[b["struct"]])
        if "natVal" in o:
            return H("natVal", o["natVal"])
        if "strVal" in o:
            return H("strVal", o["strVal"])
        if "mdata" in o:
            raise SystemExit("mdata in export: rerun lean4export without --export-mdata")
        raise SystemExit(f"unknown expr {str(o)[:200]}")

    def decl(self, kind, d):
        E = self.exprs
        name = self.cname(d["name"])
        parts = [kind, name, "|".join(self.bname(u) for u in d["levelParams"]), E[d["type"]]]
        for key in ("value",):
            if key in d:
                parts.append(E[d[key]])
        for key in ("hints", "safety", "isUnsafe", "kind", "numParams", "numIndices", "numNested", "isRec",
                    "isReflexive", "cidx", "numFields", "numMotives", "numMinors", "k"):
            if key in d:
                parts.append(f"{key}={json.dumps(d[key], sort_keys=True)}")
        for key in ("all", "ctors"):
            if key in d:
                parts.append(f"{key}=" + ",".join(self.cname(x) for x in d[key]))
        if "induct" in d:
            parts.append("induct=" + self.cname(d["induct"]))
        if "rules" in d:
            for r in d["rules"]:
                parts.append(H("rule", self.cname(r["ctor"]), str(r["nfields"]), E[r["rhs"]]))
        dig = H(*parts)
        self.stmt[name] = H(parts[0], parts[2], parts[3])
        if self.alias:
            comps = self.names[d["name"]]
            flat = tuple(c if isinstance(c, str) else f"#{c[1]}" for c in comps)
            mapped = self.rename(flat) if self.rename else flat
            if mapped in self.alias:
                self.alias_src_seen.add(".".join(mapped))
            elif mapped in self.alias.values():
                self.alias_dst_seen.add(".".join(mapped))
        if name in self.decls and self.decls[name][1] != dig:
            raise SystemExit(f"two different declarations map to {name} (the rename map is not injective here)")
        self.decls[name] = (kind, dig)


def explain(old, new, name, out=print):
    """Print the first place where the declaration `name` differs (diagnostic for a FAIL)."""
    do, dn = json.loads(old.raw_d[name]), json.loads(new.raw_d[name])

    def show(dump, o):
        r = {}
        for k, v in o.items():
            if k in ("name", "typeName", "induct") and isinstance(v, int):
                r[k] = dump.cname(v)
            else:
                r[k] = v
        return r

    def walk(i, j, path, depth=0):
        if old.exprs[i] == new.exprs[j]:
            return False
        a, b = json.loads(old.raw_e[i]), json.loads(new.raw_e[j])
        ka = [k for k in a if k != "ie"][0]
        kb = [k for k in b if k != "ie"][0]
        if ka == kb and isinstance(a[ka], dict):
            for f in ("fn", "arg", "type", "value", "body", "struct", "expr"):
                if f in a[ka] and f in b[kb] and walk(a[ka][f], b[kb][f], path + [f], depth + 1):
                    return True
            nm = lambda d, x, k: (d.bname(x[k]["name"]) if k in ("lam", "forallE", "letE") else
                                  d.cname(x[k]["name"]) if k == "const" else None)
            out(f"  at {'/'.join(path)}: old {ka} {nm(old, a, ka)} {str(a)[:300]}")
            out(f"  at {'/'.join(path)}: new {kb} {nm(new, b, kb)} {str(b)[:300]}")
            return True
        out(f"  at {'/'.join(path)}: old {str(a)[:300]}")
        out(f"  at {'/'.join(path)}: new {str(b)[:300]}")
        return True

    out(f"EXPLAIN {name}")
    for f in ("type", "value"):
        if f in do and f in dn and walk(do[f], dn[f], [f]):
            return
    out(f"  fields old: {show(old, do)}")
    out(f"  fields new: {show(new, dn)}")


def main():
    args = sys.argv[1:]
    want_explain = "--explain" in args
    if want_explain:
        args.remove("--explain")
    roots = None
    if "--roots" in args:
        i = args.index("--roots")
        roots = [l.strip() for l in open(args[i + 1]) if l.strip()]
        del args[i:i + 2]
    old_p, new_p, ren_p = args
    spec = json.load(open(ren_p))
    ren = Renamer(spec)
    alias = spec.get("proofAlias", {})
    alias_ok = True
    for a, b in alias.items():
        if not (a.split(".")[-1].startswith("_proof_") and b.split(".")[-1].startswith("_proof_")):
            print(f"ALIAS-REFUSED {a} -> {b}: not auxiliary theorems")
            alias_ok = False
    old = Dump(old_p, ren, keep_raw=want_explain, alias=alias)
    calias = spec.get("copyAlias", {})
    new = Dump(new_p, None, keep_raw=want_explain, alias=calias)
    print(f"old: {len(old.decls)} declarations ({old_p}); new: {len(new.decls)} declarations ({new_p})")
    print(f"exporter: old {old.meta and old.meta.get('exporter')}, new {new.meta and new.meta.get('exporter')}")
    only_old = sorted(set(old.decls) - set(new.decls))
    only_new = sorted(set(new.decls) - set(old.decls))
    differ = sorted(n for n in set(old.decls) & set(new.decls) if old.decls[n] != new.decls[n])
    rdup = set(spec.get("realizedDup", []))
    realized_ok = [n for n in differ if n in rdup and old.decls[n][0] == new.decls[n][0] == "thm"
                   and old.stmt[n] == new.stmt[n]]
    differ = [n for n in differ if n not in realized_ok]
    # the auxiliary match splitters such a lemma's proof uses are private to the module that realized it
    # (`_private.<Module>.#<k>.<Def>.match_<i>.splitter`): pair them across modules by the stripped name, with the
    # same kind and statement digest, only when `<Def>` has a realizedDup equation lemma that differs here.
    priv = re.compile(r"^_private\.[A-Za-z0-9_.]+?\.#\d+\.(.+\.match_\d+\.splitter)$")
    rdefs = {n.rsplit(".", 1)[0] for n in realized_ok}
    def strip(n):
        m = priv.match(n)
        return m.group(1) if m and m.group(1).split(".match_")[0] in rdefs else None
    so = {}
    for n in only_old:
        if strip(n):
            so.setdefault(strip(n), []).append(n)
    sn = {}
    for n in only_new:
        if strip(n):
            sn.setdefault(strip(n), []).append(n)
    aux_ok = []
    for k in sorted(set(so) & set(sn)):
        if len(so[k]) == len(sn[k]) == 1:
            a, b = so[k][0], sn[k][0]
            if old.decls[a][0] == new.decls[b][0] and old.stmt[a] == new.stmt[b]:
                aux_ok.append((a, b))
    only_old = [n for n in only_old if n not in {a for a, _ in aux_ok}]
    only_new = [n for n in only_new if n not in {b for _, b in aux_ok}]
    same = len(set(old.decls) & set(new.decls)) - len(differ)
    print(f"identical after renaming: {same}")
    for label, lst in (("ONLY-IN-OLD (mapped name)", only_old), ("ONLY-IN-NEW", only_new),
                       ("DIFFERENT", differ)):
        print(f"{label}: {len(lst)}")
        for n in lst[:50]:
            print(f"  {n}")
    print(f"REALIZED-DUP (equation lemma realized in several modules; theorem, identical statement, proof from "
          f"another module's copy): {len(realized_ok)}")
    for n in realized_ok:
        print(f"  {n}")
    print(f"REALIZED-DUP-AUX (private match splitter of such a lemma, same statement, other module): {len(aux_ok)}")
    for a, b in aux_ok:
        print(f"  {a} ~ {b}")
    for a, b in alias.items():
        if not (a in old.alias_src_seen and b in old.alias_dst_seen):
            # at most one of the two auxiliaries is declared in this dump (another import group holds the pair):
            # nothing is merged here; a lone source is only renamed, and injectivity is still checked above
            print(f"proof alias {a} -> {b}: " + ("not in this dump (unused)"
                  if a not in old.alias_src_seen and b not in old.alias_dst_seen else
                  f"only {'the source' if a in old.alias_src_seen else 'the target'} in this dump (no merge)"))
            continue
        ok = a in old.alias_src_seen and b in old.alias_dst_seen and old.decls.get(b, ("",))[0] == "thm"
        print(f"proof alias {a} -> {b}: " + ("identical in the old dump (type and value), merged" if ok
                                               else "NOT VERIFIED"))
        alias_ok = alias_ok and ok
    n_used = n_unused = 0
    for a, b in calias.items():
        if a not in new.alias_src_seen:
            n_unused += 1
            continue
        if b in new.alias_dst_seen:
            n_used += 1
        else:
            print(f"copy alias {a} -> {b}: NOT VERIFIED (target not declared in the new dump)")
            alias_ok = False
    if calias:
        print(f"copy aliases: {len(calias)} listed; {n_used} verified identical in the new dump (merged); "
              f"{n_unused} not reached by the roots (unused)")
    bad = bool(only_old or only_new or differ) or not alias_ok
    if want_explain:
        for n in differ[:50]:
            explain(old, new, n)
    if roots is not None:
        miss = [r for r in roots if r not in new.decls or r not in old.decls]
        print(f"roots: {len(roots)} required, {len(miss)} missing")
        for r in miss[:50]:
            print(f"  MISSING-ROOT {r}")
        bad = bad or bool(miss)
    unused = ren.unused(json.load(open(ren_p)))
    for r in unused:
        print(f"note: rename rule never used: {r}")
    print("KERNEL_COMPARE " + ("FAIL" if bad else "PASS"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
