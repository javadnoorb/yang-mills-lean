# Reference check (Q33), 2026-11-27

Scope: the publication drafts (CREDITS.md, TRANSPARENCY.md, README.md, NOTICE) [local path redacted] and the two OPE notes of 2026-11-27.
Method: Crossref API (journal data, DOI), arXiv abs pages (authors, title), INSPIRE (Jamin), GitHub API (repos, commits, licenses),
text extraction of the arXiv PDFs (Jamin, Zoller–Chetyrkin, Laine et al.) and of the Clay PDF to check the attributed equations.
Web content treated as data. The drafts were NOT edited. README.md contains no bibliographic citations beyond the Jaffe–Witten
mention (no change needed); NOTICE quotes the OpenAI NOTICE text, which matches the upstream file (checked, first paragraph).

## Table

| # | Citation as written | Verified data | Status | Source |
|---|---|---|---|---|
| 1 | A. Jaffe, E. Witten, *Quantum Yang–Mills theory*, Clay problem description (2000), `yangmills.pdf` | Title and authors match the PDF; the PDF is undated; year 2000 = Clay announcement. Official page: https://www.claymath.org/millennium/yang-mills-the-maths-gap/ ; PDF: https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf (HTTP 200, application/pdf). The PDF cites OS as its ref [35] (CMP 31 (1973) 83 and CMP 42 (1975) 281), Streater–Wightman as [45], Osterwalder–Seiler as [36], Bałaban as [2], [3] | OK | claymath.org (above) |
| 2 | R. F. Streater, A. S. Wightman, *PCT, Spin and Statistics, and All That* | W. A. Benjamin, New York, 1964 (JW ref [45]); reprint Princeton UP 2000/2001, doi:10.1515/9781400884230 | OK (add publisher/year) | doi.org/10.1515/9781400884230 |
| 3 | K. Osterwalder, R. Schrader, CMP 31 (1973) 83 | *Axioms for Euclidean Green's functions*, CMP 31 (1973) 83–112, doi:10.1007/BF01645738 | OK | doi.org/10.1007/BF01645738 |
| 4 | same, CMP 42 (1975) 281 | *Axioms for Euclidean Green's functions II*, CMP 42 (1975) 281–305, doi:10.1007/BF01608978 | OK | doi.org/10.1007/BF01608978 |
| 5 | K. G. Wilson, *Confinement of quarks*, PRD 10 (1974) 2445 | PRD 10, 2445–2459, doi:10.1103/PhysRevD.10.2445 | OK | doi.org/10.1103/PhysRevD.10.2445 |
| 6 | M. Jamin, *The scalar gluonium correlator: large-β₀ and beyond*, JHEP 05 (2012) 094, arXiv:1202.1169 | **JHEP 04 (2012) 099** (INSPIRE: journal_volume 04, artid 099, 2012; Crossref doi:10.1007/JHEP04(2012)099). Title, arXiv id OK. Eqs.: (2.2) is the $c_{n,k}L^k$ expansion of $\Pi_{G^2}$, (2.6) the operator $J_G$, (2.7) the β function, (2.8) $\theta^\mu_\mu=-J_G$: consistent with "eqs. 2.2, 2.6–2.8" | **FIX** | https://inspirehep.net/api/literature?q=arxiv:1202.1169 ; doi.org/10.1007/JHEP04(2012)099 |
| 7 | K. G. Chetyrkin, B. A. Kniehl, M. Steinhauser, NPB 510 (1998) 61, hep-ph/9708255 | *Decoupling relations to O(α_s³) and their connection to low-energy theorems*, NPB 510, 61–87, doi:10.1016/S0550-3213(97)00649-4 | OK | arxiv.org/abs/hep-ph/9708255 |
| 8 | A. L. Kataev, N. V. Krasnikov, A. A. Pivovarov, NPB 198 (1982) 508; erratum hep-ph/9612326 | *Two-loop calculations for the propagators of gluonic currents*, NPB 198, 508–518; erratum NPB 490 (1997) 505–507, hep-ph/9612326 | OK (optionally add erratum journal ref) | doi.org/10.1016/0550-3213(82)90338-8 |
| 9 | Novikov, Shifman, Vainshtein, Zakharov, *Are all hadrons alike?*, NPB 191 (1981) 301 | NPB 191, 301–369 | OK | doi.org/10.1016/0550-3213(81)90303-5 |
| 10 | J. C. Collins, A. Duncan, S. D. Joglekar, PRD 16 (1977) 438 | *Trace and dilatation anomalies in gauge theories*, PRD 16, 438–449 | OK | doi.org/10.1103/PhysRevD.16.438 |
| 11 | N. K. Nielsen, NPB 120 (1977) 212 | *The energy-momentum tensor in a non-Abelian quark gluon theory*, NPB 120, 212–220 | OK | doi.org/10.1016/0550-3213(77)90040-2 |
| 12 | W. E. Caswell, PRL 33 (1974) 244 | *Asymptotic behavior of non-Abelian gauge theories to two-loop order*, PRL 33, 244–246 | OK | doi.org/10.1103/PhysRevLett.33.244 |
| 13 | D. R. T. Jones, NPB 75 (1974) 531 | *Two-loop diagrams in Yang–Mills theory*, NPB 75, 531–538 | OK | doi.org/10.1016/0550-3213(74)90093-5 |
| 14 | I. Montvay, G. Münster, *Quantum Fields on a Lattice* | Cambridge UP, 1994, doi:10.1017/CBO9780511470783 | OK (add publisher/year) | doi.org/10.1017/CBO9780511470783 |
| 15 | H. J. Rothe, *Lattice Gauge Theories* | World Scientific Lecture Notes in Physics (1st ed. 1992; 4th ed. 2012, doi:10.1142/8229) | OK (add publisher; edition) | doi.org/10.1142/8229 |
| 16 | T. Bałaban's UV-stability papers on lattice gauge theory (CMP, 1984–1989) | The series runs from CMP 85 (1982) onward, e.g. CMP 102 (1985) 255 (3D, JW ref [2]) and CMP 116 (1988) 1 (RG approach I, JW ref [3]); "1984–1989" is not accurate | **FIX** (minor) | doi.org/10.1007/BF01229380 ; doi.org/10.1007/BF01239022 |
| 17 | C. Vafa, E. Witten, PRL 53 (1984) 535 | *Parity conservation in quantum chromodynamics*, PRL 53, 535–536 | OK | doi.org/10.1103/PhysRevLett.53.535 |
| 18 | Osterwalder–Seiler, Ann. Phys. 110 (1978) 440 | *Gauge field theories on a lattice*, Ann. Phys. 110, 440–471 (JW list it as "Gauge theories on the lattice") | OK (title can be added) | doi.org/10.1016/0003-4916(78)90039-8 |
| 19 | OpenAI Yang–Mills Lean submission, github.com/yang-mills-group/OpenAI-YM-20261028, commit 3456e5e75cf8d4cd558955a5c7638fba2d68f464 "Import original October 28 OpenAI Yang-Mills submission", Apache-2.0; upstream NOTICE quote with revision eea94292… | Repo exists, license Apache-2.0, commit and message match; NOTICE paragraph matches verbatim | OK | https://github.com/yang-mills-group/OpenAI-YM-20261028 |
| 20 | Yang–Mills group (chaired by D. Gross), yang-mills-group/YM commit 55ba9fc, Assessment 1, `docs/assessment-1.pdf`, 10 Nov 2026, 35 pages | Commit 55ba9fc36293… "Assemble October Yang–Mills assessment and verification"; PDF dated "Nov 10, 2026", 35 pages, Apache-2.0. The assessment/README do not name a chair; "chaired by D. Gross" rests on press reports only (committee: Gross chair, Douglas, Jaffe, Klebanov, Nekrasov, hosted by KITP) | OK (chair claim secondary; consider "convened by D. Gross, per press reports" or drop) | https://github.com/yang-mills-group/YM |
| 21 | OSReconstruction (Xi Yin), github.com/xiyin137/OSreconstruction, `os-reconstruction/` at cf0904e3 | Repo exists, Apache-2.0, commit cf0904e34a7c… exists; owner login xiyin137; the real name "Xi Yin" is not stated in the files I read | OK (name unverified) | https://github.com/xiyin137/OSreconstruction |
| 22 | gaussian-field and lgt (M. R. Douglas) | github.com/mrdouglasny/gaussian-field and /lgt exist, both Apache-2.0 | OK | https://github.com/mrdouglasny/lgt |
| 23 | L. Alpöge, E. Sussman, *YM4 Lean*, github.com/ethanwsussman/Yang--Mills-LLM-experiment (commit 3932084a), no licence | Repo exists (owner ethanwsussman, description "with Levent Alpoge"), head commit 3932084a, no license reported by GitHub; the repo has no title "YM4 Lean" (it is "Yang–Mills-LLM-experiment"; "YM4 Lean" is the project's label) | OK (title wording: see replacement) | https://github.com/ethanwsussman/Yang--Mills-LLM-experiment |
| 24 | Mathlib at 81a5d257 | commit 81a5d257c8e4… exists | OK | https://github.com/leanprover-community/mathlib4 |
| 25 | M. F. Zoller, K. G. Chetyrkin, JHEP 12 (2012) 119, arXiv:1209.1516; eqs. (1.1), (2.4), (3.4), (3.5), (4.1), (4.2)–(4.6) | JHEP 12 (2012) 119, doi:10.1007/JHEP12(2012)119. Text: (1.1) defines $T^{\mu\nu;\rho\sigma}(q)$; (3.4) the tensor structure $T^{(T)}$; (4.1) gives $Q^2 \frac{d}{dQ^2}C_0^{(T)} = \frac{1}{16\pi^2}(-\frac{1}{10}n_g - \frac1{20}n_f d_R)+\dots$, so $-n_g/(160\pi^2)$ at $n_f=0$ (matches); (4.3)–(4.6) are the trace relation and the $O_1$ correlator | OK | arxiv.org/abs/1209.1516 |
| 26 | M. Laine, L. Niemi, S. Procacci, K. Rummukainen, JHEP 11 (2022) 126, arXiv:2209.13804; eq. (2.1), footnote to (A.21) | JHEP 11 (2022) 126, doi:10.1007/JHEP11(2022)126. (2.1): $\chi=c_\chi\epsilon g^2F^aF^a$, $c_\chi=1/(64\pi^2)$ (matches). Footnote 8 to (A.21) gives the continuum expression with $d_Ac_\chi^2g^4\omega^4$ (matches) | OK | arxiv.org/abs/2209.13804 |
| 27 | Hollands–Kopper, arXiv:1105.3375 (CMP 313 (2012) 257) | *The operator product expansion converges in perturbative field theory*, CMP 313, 257–290 | OK | doi.org/10.1007/s00220-012-1457-4 |
| 28 | Holland–Hollands–Kopper, arXiv:1411.1785 | *The OPE converges in massless φ⁴₄-theory*, CMP 342 (2015) 385–440 | OK (add journal) | doi.org/10.1007/s00220-015-2486-6 |
| 29 | Holland–Hollands, *Associativity of the OPE*, arXiv:1507.07730 | *Associativity of the operator product expansion*, J. Math. Phys. 56 (2015) 122303 | OK (add journal) | doi.org/10.1063/1.4937811 |
| 30 | Fröb–Holland, arXiv:1603.08012 | Authors/title match (M. B. Fröb, J. Holland); INSPIRE lists no journal publication | OK | arxiv.org/abs/1603.08012 |
| 31 | Fröb–Holland–Hollands, "arXiv number 1511.0942x truncated" | arXiv:1511.09425, *All-order bounds for correlation functions of gauge-invariant operators in Yang–Mills theory*, J. Math. Phys. 57 (2016) 122301 | **FIX** (fill in id) | arxiv.org/abs/1511.09425 ; doi.org/10.1063/1.4967747 |
| 32 | Karrila–Virtanen–Webb, arXiv:2503.21326 (2025) | *Operator product expansions of derivative fields in the sine-Gordon model*; published J. Stat. Phys. 193 (2026) 38, doi:10.1007/s10955-026-03585-3. Abstract-level content in the note is consistent | OK (add journal) | arxiv.org/abs/2503.21326 |
| 33 | Hollands, arXiv:0705.3340 | *Renormalized quantum Yang–Mills fields in curved spacetime*, Rev. Math. Phys. 20 (2008) 1033–1172 | OK (add journal) | doi.org/10.1142/S0129055X08003420 |
| 34 | Bostelmann, math-ph/0502004 | J. Math. Phys. 46 (2005) 082304 | OK (add journal) | doi.org/10.1063/1.2007567 |
| 35 | Osborn–Petkou, Ann. Phys. 231 (1994) 311 | *Implications of conformal invariance in field theories for general dimensions*, Ann. Phys. 231, 311–362 | OK | doi.org/10.1006/aphy.1994.1045 |
| 36 | NSVZ, *Wilson's OPE: can it fail?*, NPB 249 (1985) 445 | NPB 249, 445–471 | OK | doi.org/10.1016/0550-3213(85)90087-2 |
| 37 | Jacobsen, arXiv:2506.00284 (Routes table: withdrawn) | *A constructive proof of existence and mass gap for pure SU(3) Yang–Mills in four-dimensional space-time*; arXiv page shows "withdrawn" | OK | arxiv.org/abs/2506.00284 |
| 38 | Bochicchio–Papinutto–Scardino (Nucl. Phys. B, 2025, "from the search snippet") | arXiv:2401.09312, *On the structure of the large-N expansion in SU(N) Yang–Mills theory*, NPB 1015 (2025) 116887, doi:10.1016/j.nuclphysb.2025.116887 (title/journal from search results and arXiv; abstract: short-distance asymptotics of the generating functional of twist-2 correlators) | **FIX** (add full data) | arxiv.org/abs/2401.09312 |
| 39 | "Vicari et al.; Aguado–Seiler hep-lat/0505004" for the negative sign of $\langle q(x)q(0)\rangle$ in 4D YM | hep-lat/0505004 is *Perturbation theory for O(3) topological charge correlators*, NPB 723 (2005) 234: the O(3) sigma model in 2D, not 4D Yang–Mills. Better sources: E. Seiler, I. Stamatescu (MPI preprint 1987); E. Seiler, *Some more remarks on the Witten–Veneziano formula for the η′ mass*, PLB 525 (2002) 355 (doi:10.1016/S0370-2693(01)01469-1); Vicari–Panagopoulos, Phys. Rep. 470 (2009) 93 (not re-verified) | **FIX** | arxiv.org/abs/hep-lat/0505004 ; doi.org/10.1016/S0370-2693(01)01469-1 |
| 40 | Duff, $c=\pi^4C_T/40$, $c_{vector}=1/10$ (general knowledge) | Not checked (no precise citation given); the conformal-anomaly coefficient $c=1/10$ for a vector is standard | not checked | n/a |

Tally: 40 rows: 34 OK (several with optional additions), 5 FIX (rows 6, 16, 31, 38, 39), 0 NOT FOUND, 1 not checked (row 40).

## Proposed replacements (exact text; drafts not edited)

### CREDITS.md
1. Jamin (wrong journal reference):
   old: `JHEP 05 (2012) 094, arXiv:1202.1169. Read.`
   new: `JHEP 04 (2012) 099, arXiv:1202.1169. Read.`
2. Bałaban dates:
   old: `(Commun. Math. Phys., 1984–1989)`
   new: `(Commun. Math. Phys., 1980s; e.g. 102 (1985) 255 and 116 (1988) 1)`
3. Streater–Wightman (optional, add publication data):
   old: `(R. F. Streater, A. S. Wightman, *PCT, Spin and Statistics, and All That*)`
   new: `(R. F. Streater, A. S. Wightman, *PCT, Spin and Statistics, and All That*, W. A. Benjamin, New York, 1964)`
4. Osterwalder–Schrader (optional, titles):
   old: `(K. Osterwalder, R. Schrader, Commun. Math. Phys. 31 (1973) 83 and 42 (1975) 281)`
   new: `(K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions*, Commun. Math. Phys. 31 (1973) 83 and *II*, 42 (1975) 281)`
5. Osterwalder–Seiler (optional title):
   old: `(Osterwalder–Seiler, Ann. Phys. 110 (1978) 440)`
   new: `(K. Osterwalder, E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110 (1978) 440)`
6. Textbooks (optional):
   old: `I. Montvay, G. Münster, *Quantum Fields on a Lattice*; H. J. Rothe, *Lattice Gauge Theories* (lattice`
   new: `I. Montvay, G. Münster, *Quantum Fields on a Lattice* (Cambridge University Press, 1994); H. J. Rothe, *Lattice Gauge Theories* (World Scientific) (lattice`
7. Chair claim (optional, softer):
   old: `**The Yang–Mills group** (chaired by D. Gross)`
   new: `**The Yang–Mills group** (convened by D. Gross, according to press reports)`
8. Alpöge–Sussman title (optional; the repository is not titled "YM4 Lean"):
   old: `L. Alpöge, E. Sussman, *YM4 Lean*, https://github.com/ethanwsussman/Yang--Mills-LLM-experiment`
   new: `L. Alpöge, E. Sussman, *Yang–Mills-LLM-experiment* (YM4 Lean statement), https://github.com/ethanwsussman/Yang--Mills-LLM-experiment`
9. Clay URL (add after "on claymath.org (PDF `yangmills.pdf`)"):
   old: `on claymath.org (PDF `yangmills.pdf`)`
   new: `on claymath.org (https://www.claymath.org/millennium/yang-mills-the-maths-gap/ ; PDF https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf)`

### TRANSPARENCY.md
1. old: `| M. Jamin, JHEP 05 (2012) 094 |`
   new: `| M. Jamin, JHEP 04 (2012) 099 |`
2. old: `Bałaban's ultraviolet stability` — no change needed (no dates given there).
3. (Optional) old: `(\`yang-mills-group/YM\`, assessment 1, 10 Nov 2026)` — correct as is.

### README.md, NOTICE
No bibliographic change needed. NOTICE's quoted upstream paragraph matches the upstream file.

### notes/study-ope-clauses-2026-11-27.md (working notes, not a draft; apply when convenient)
1. old: `Fröb–Holland–Hollands, "All-order bounds for correlation functions of gauge-invariant operators in Yang–Mills\n  theory" (cited there; arXiv number 1511.0942x truncated in the search result, not read)`
   new: the same with `arXiv:1511.09425, J. Math. Phys. 57 (2016) 122301` in place of the truncated number (abstract not read).
2. old: `Karrila–Virtanen–Webb ... arXiv:2503.21326 (2025)` new: `arXiv:2503.21326 (J. Stat. Phys. 193 (2026) 38)`.
3. old: `Bochicchio–Papinutto–Scardino (Nucl. Phys. B, 2025, from the search snippet)` new: `Bochicchio–Papinutto–Scardino, "On the structure of the large-N expansion in SU(N) Yang–Mills theory", arXiv:2401.09312, Nucl. Phys. B 1015 (2025) 116887`.
4. old: `(Vicari et al.; Aguado–Seiler hep-lat/0505004; general knowledge, not re-read)` new: `(Seiler–Stamatescu 1987; Seiler, PLB 525 (2002) 355; Vicari–Panagopoulos, Phys. Rep. 470 (2009) 93; general knowledge, not re-read; hep-lat/0505004 treats the 2D O(3) model, not 4D YM)`.
5. Hollands–Kopper line: add `CMP 313 (2012) 257` is already present; add `CMP 342 (2015) 385` after `Holland–Hollands–Kopper, arXiv:1411.1785`, `J. Math. Phys. 56 (2015) 122303` after `arXiv:1507.07730`, `Rev. Math. Phys. 20 (2008) 1033` after `arXiv:0705.3340`, `J. Math. Phys. 46 (2005) 082304` after `math-ph/0502004`.
6. Jamin also appears with the wrong reference in `notes/constants-check-2026-11-13.md` line 134: `JHEP 05 (2012) 094` -> `JHEP 04 (2012) 099`.

### notes/review-ope-laws-adversarial-2026-11-27.md
Only citation: "Zoller–Chetyrkin eq. (4.1)": verified, no change.

## Notes
* NOT FOUND: none. Every citation resolved to a real record.
* The Bałaban papers, Osterwalder–Schrader papers and Streater–Wightman are verified by bibliographic record only; whether the Lean definitions agree with their content is outside this check (the drafts already say so).
* Equation attributions verified against the text: Jamin (2.2), (2.6)–(2.8); ZC (1.1), (3.4), (4.1) including the numerical coefficient; Laine (2.1) and the continuum formula in footnote 8 to (A.21). ZC (2.4), (3.5), (4.2)–(4.6) exist and have the described type of content, not checked formula by formula.
