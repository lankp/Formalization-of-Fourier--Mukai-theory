# Manuscripts

The current versions of the two papers this repository formalizes, newer than their arXiv
postings.  Statements are read from here; results are cited by number and TeX label.

| paper | files |
|---|---|
| **GL26**: E. Guisado Villalgordo and P. Lank, *Relative Fourier–Mukai theory for algebraic spaces* (arXiv:2609.01298) | `GL26/main.tex`, `GL26/mainbib.bib`, `GL26/main.pdf` |
| **LP26**: P. Lank and B. Pauwels, *Gluing weak approximability along recollements* (arXiv:2610.22161) | `LP26/main.tex`, `LP26/mainbib.bib`, `LP26/main.pdf` |

The maintainer updates these files and informs the orchestrator; nobody else edits them.

The formalization follows these manuscripts: every numbered result has a tagged Lean
declaration in the file of its subject, whose statement implies the printed one (`CLAUDE.md`,
hard rule 3).  A
point where the Lean cannot follow the text is put to the maintainer, who may change the
manuscript; LaTeX written for the papers follows [`LATEX_CONVENTIONS.md`](LATEX_CONVENTIONS.md).
After a manuscript is replaced, `results/COVERAGE.md` is re-checked against the new numbering.
