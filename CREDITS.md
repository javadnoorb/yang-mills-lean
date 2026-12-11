# Credits and sources

## Who made this

* **AI agents** (Claude Code, running Anthropic's Claude models) drafted the statement, the Lean code, the
  controls, the reviews and these documents, under the maintainer's direction. Details: [TRANSPARENCY.md](TRANSPARENCY.md).
* **javadnoorb** (maintainer) directed the work, made the decisions recorded in TRANSPARENCY.md and CHANGELOG.md,
  and is responsible for errors.

## The problem

* A. Jaffe and E. Witten, *Quantum Yang–Mills theory*, official problem description for the Clay Mathematics
  Institute Millennium Prize Problems (2000), on claymath.org (https://www.claymath.org/millennium/yang-mills-the-maths-gap/ ; PDF https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf). The Target is an attempt to state this problem in Lean. Jaffe–Witten cite the Wightman
  axioms (R. F. Streater, A. S. Wightman, *PCT, Spin and Statistics, and All That*, W. A. Benjamin, New York, 1964) and the Osterwalder–Schrader
  axioms (K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions*, Commun. Math. Phys. 31 (1973) 83 and *II*, 42 (1975) 281) for the axiomatic
  properties. K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974) 2445, for the lattice action used in
  Part B. (The Streater–Wightman, Osterwalder–Schrader and Wilson references were written out for this release from
  general knowledge; the Lean definitions were not compared with these texts line by line.)

## The work it grew from

* **OpenAI Yang–Mills Lean submission**, https://github.com/yang-mills-group/OpenAI-YM-20261028, commit
  `3456e5e75cf8d4cd558955a5c7638fba2d68f464` ("Import original October 28 OpenAI Yang-Mills submission"),
  Apache-2.0. The Target began as an audit of its public statement `JointExistence`. Two of its files are the
  base of this package: `YangMillsTarget/Wightman.lean` (its `PublicTheory.lean`, unchanged) and
  `YangMillsTarget/WilsonLattice.lean` (its `PublicWilson.lean`, with additions); `YangMillsTarget/Continuation.lean`
  copies ten definitions of its `ChallengeSpec.lean` (bodies unchanged, names changed). Its NOTICE says these adapt earlier challenge and solution sources at
  revision `eea94292e31734d46498be7836d7e8fa50ca8cd2`. See [NOTICE](NOTICE).
* **The Yang–Mills group** (convened by D. Gross, according to press reports), https://github.com/yang-mills-group/YM, commit `55ba9fc`,
  Assessment 1 of the OpenAI construction (`docs/assessment-1.pdf`, 10 Nov 2026): read; it led to the Part B
  relaxation of 2026-11-14.

## The strong-coupling lattice package (`Lattice/`)

* K. Osterwalder, E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110 (1978) 440, and E. Seiler, *Gauge
  Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics
  159, Springer, Berlin, 1982: the theorems formalized (area law and exponential clustering at strong coupling,
  reflection positivity, the transfer matrix and its gap). The proofs in `Lattice/` follow a different, simpler
  route for the upper bounds (TRANSPARENCY.md §8). Cited from general knowledge; not re-read for this release.
* K. G. Wilson, *Confinement of quarks* (above): the lattice action and the area-law criterion.
* `Lattice/ChallengeSpec.lean` is a file of the OpenAI submission (below and [NOTICE](NOTICE)), included only
  because `Lattice/StrongSpec.lean` builds on it; the lattice files do not refer to its definitions.

## Lean libraries

| Work | What was used | License |
|---|---|---|
| [Lean 4](https://github.com/leanprover/lean4), Lake, `leanchecker` | prover, build tool, kernel replay | Apache-2.0 |
| [Mathlib](https://github.com/leanprover-community/mathlib4) at `81a5d257` | every file builds on it | Apache-2.0 |
| [OSReconstruction](https://github.com/xiyin137/OSreconstruction) (Xi Yin), `os-reconstruction/` at `cf0904e3` | compared with Part A, and a bridge proved in the development repository (not published) (Part A gives its Wightman record); not a dependency of this package, nothing copied | Apache-2.0 |
| [gaussian-field](https://github.com/mrdouglasny/gaussian-field) (M. R. Douglas) | a dependency of OSReconstruction for that bridge; not used here | Apache-2.0 |
| [lgt](https://github.com/mrdouglasny/lgt) (M. R. Douglas) | compared with the development repository's lattice files; nothing copied | Apache-2.0 |
| L. Alpöge, E. Sussman, *Yang–Mills-LLM-experiment* (YM4 Lean statement), https://github.com/ethanwsussman/Yang--Mills-LLM-experiment (commit `3932084a`) | its statement was read and compared with the Target in the development repository | **no license file**: cited only; none of its code is included here |

## Physics sources for the constants and the reviews

All bibliographic data below (authors, title, journal, volume, year, first page) were checked against Crossref,
INSPIRE, arXiv or the publisher on 2026-11-27 by an AI agent (five corrections made). How deeply each was read is in TRANSPARENCY.md §6. "From memory" means the reviewing agent cited it without
re-reading it; those equation numbers are unverified.

* M. Jamin, *The scalar gluonium correlator: large-β₀ and beyond*, JHEP 04 (2012) 099, arXiv:1202.1169. Read.
* H. Osborn, A. Petkou, *Implications of conformal invariance in field theories for general dimensions*, Ann. Phys.
  231 (1994) 311 (free-field stress-tensor two-point function, `C_T`; bibliographic record verified; the result was
  used from general knowledge and the paper itself was not read for this release).
* M. F. Zoller, K. G. Chetyrkin, JHEP 12 (2012) 119, arXiv:1209.1516 (a published perturbative result for the
  stress-tensor correlator, matched against the leading law in the 2026-11-27 study of short-distance laws; eqs. (1.1), (3.4), (4.1) checked in the text
  extraction in the reference check of 2026-11-27).
* K. G. Chetyrkin, B. A. Kniehl, M. Steinhauser, Nucl. Phys. B 510 (1998) 61, hep-ph/9708255 (through Jamin).
* A. L. Kataev, N. V. Krasnikov, A. A. Pivovarov, Nucl. Phys. B 198 (1982) 508; erratum hep-ph/9612326 (cited).
* V. A. Novikov, M. A. Shifman, A. I. Vainshtein, V. I. Zakharov, *Are all hadrons alike?*, Nucl. Phys. B 191 (1981)
  301 (from memory).
* J. C. Collins, A. Duncan, S. D. Joglekar, Phys. Rev. D 16 (1977) 438; N. K. Nielsen, Nucl. Phys. B 120 (1977) 212
  (trace anomaly; from memory).
* W. E. Caswell, Phys. Rev. Lett. 33 (1974) 244; D. R. T. Jones, Nucl. Phys. B 75 (1974) 531 (two-loop β function;
  from memory; the journal references were written out for this release).
* I. Montvay, G. Münster, *Quantum Fields on a Lattice* (Cambridge University Press, 1994); H. J. Rothe, *Lattice Gauge Theories* (World Scientific) (lattice
  conventions; from memory).
* Cited in the reviews' physics arguments, from general knowledge: T. Bałaban's ultraviolet-stability papers on
  lattice gauge theory (Commun. Math. Phys., 1980s; e.g. 102 (1985) 255 and 116 (1988) 1), C. Vafa and E. Witten on parity conservation in QCD
  (Phys. Rev. Lett. 53 (1984) 535), and the cluster-expansion literature (K. Osterwalder, E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110 (1978) 440).

## Software

Python, SymPy and NumPy (the constants-check scripts in `notes/scripts/`).
