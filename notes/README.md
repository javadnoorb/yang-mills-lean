# Review notes (historical)

This folder holds the AI review notes of the Target as they were written at the time, published unedited except
for the redactions listed in [TRANSPARENCY.md](../TRANSPARENCY.md) §7. Read them as history:

* **Severity words** ("serious", "HIGH", "fatal", ...) are the reviewers' own and refer to the version reviewed at
  the time, not to the current Target v6. Every finding and what was done about it is summarized version by version
  in [CHANGELOG.md](../CHANGELOG.md), and the errors in [TRANSPARENCY.md](../TRANSPARENCY.md) §4.
* **Names and references** are those of the time: older Lean names (renamings in CHANGELOG, "Names", "Release
  polish", "Readability"), internal job numbers (Q25, Q28, ...), section numbers of earlier drafts of the README and
  TRANSPARENCY, and files of the private development repository that are not published. In the notes, "the user" is
  the maintainer, "the session" is the coordinating AI agent, and "Statement Gate" is the rule that a change of the
  statement needs the maintainer's approval with the diff shown.

| Date | Note | What it is |
|---|---|---|
| 2026-11-13 | `isym-attack-2026-11-13.md` | first adversarial review of the draft (found the sub-sector loophole S1) |
| 2026-11-13 | `constants-check-2026-11-13.md` | independent check of the constants; scripts `scripts/ff.py`, `scripts/cas.py` |
| 2026-11-13 | `comparison-os-lgt-2026-11-13.md` | comparison with Xi Yin's OSReconstruction and M. R. Douglas's `lgt` |
| 2026-11-14 | `partB-relaxation-review-2026-11-14.md` | adversarial review of the relaxed Part B (led to Target v1) |
| 2026-11-24 | `review-IsYangMills-prepublication-2026-11-24.md` | pre-publication review (led to Target v2) |
| 2026-11-27 | `case-order-of-limits-2026-11-27.md` | design note: the case for either order of limits (Target v3) |
| 2026-11-27 | `review-o2-adversarial-2026-11-27.md` | adversarial review of Target v3 |
| 2026-11-27 | `study-ope-clauses-2026-11-27.md` | study of short-distance (OPE) clauses; scripts `scripts/q28_*.py` |
| 2026-11-27 | `review-ope-laws-adversarial-2026-11-27.md` | adversarial review of the two short-distance laws of Target v4; scripts `scripts/q29_*.py` |
| 2026-11-27 | `check-references-2026-11-27.md` | check of every bibliographic reference |
| 2026-11-27 | `review-target-v4-prepublication-2026-11-27.md` | pre-publication review of Target v4 as a whole; script `scripts/q32_checks.py` |

The Jaffe–Witten comparison table inside the 2026-11-24 review is out of date: it predates the order of limits of
v3, the laws of v4 and the changes of v5 and v6. The current table is in [TRANSPARENCY.md](../TRANSPARENCY.md) §3.
