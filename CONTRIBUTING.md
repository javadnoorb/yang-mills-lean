# Contributing

Corrections are welcome: please open an issue. An issue that points to the problem is as useful as a pull request.

The statement is the most likely place for errors. A Lean proof shows only that a stated theorem holds; if
`IsYangMills` does not mean what its documentation says, the controls can be correct and the statement still wrong.
Especially useful:

* a witness that satisfies `IsYangMills g T` but is clearly not Yang–Mills for `g`, or a reason genuine Yang–Mills
  would fail a clause;
* a clause that is vacuous, trivially satisfiable, or stronger or weaker than its documentation;
* a wrong constant or convention (the trace law `3 dim g / π⁴`; the stress-tensor law `4 dim g / π⁴` with the tensor `I_{ij,kl}(e_t)` and its
  Euclidean conventions; the next-to-leading coefficient `102/121`; the two-loop ratio `51/121`; the slope
  `11 C_A / (24π²)` and the Casimir convention; the trace form);
* answers to the open questions in TRANSPARENCY.md §3;
* a way in which the clauses together might be unsatisfiable (the release has no positive control);
* a missing credit or license notice.

The Lean files are generated from the private development repository (README, "Layout"), so a fix is made there first and the
snapshot regenerated; changes to the statement go through the review process described in TRANSPARENCY.md §1 and §2.
