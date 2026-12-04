# LaTeX conventions for the manuscripts

The maintainer's conventions.  Every piece of LaTeX written for the manuscripts in this
repository (anything prepared for the papers) follows them.  The citation key for the Stacks
Project is `StacksProject`.

## General

- No custom macros (`\newcommand`, `\def`) for mathematical notation; write things out, e.g.
  `\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}`.
- Introduce as little new notation as possible; avoid abbreviations like "let $E := \ldots$" when
  the full expression can be written.
- Abstracts are written in words only, with no mathematical symbols.
- Indent with tabs (including new indentation between environments).
- Several Stacks Project tags in one citation: `\cite[\href{https://stacks.math.columbia.edu/tag/05JV}{Tags 05JV}, \href{https://stacks.math.columbia.edu/tag/056J}{056J}, and \href{https://stacks.math.columbia.edu/tag/01AT}{01AT}]{StacksProject}`,
  i.e. the format [Tags ###, ###, and ###], not [Tag ###, Tag ###, and Tag ###].
- `\oplus` in running text, `\bigoplus` in displays.
- Keep the preamble as it is.
- Use zbMATH for references, except for the arXiv BibTeX template.  Always indent the inside of
  BibTeX entries.
- `\Cref{blah}\eqref{blahh}` to refer to things like Theorem 1(2), and `\eqref{blahh}` otherwise
  (not `\Cref{thm:blah1}` for an item).
- Put `%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%` above and below `\section` (and `\subsection`,
  `\subsubsection`, `\paragraph`, ...).
- Write `\'{e}`, not `é`.
- Say "fibered", not "Cartesian".
- If a proof ends with a diagram, add "This completes the proof."  Do not use a qed operator.

## Displays and diagrams

- `\begin{displaymath} ... \end{displaymath}` for unnumbered displays.  No `\[ ... \]`, no
  `$$ ... $$`.
- `\begin{equation} \label{...}` only when the display is referenced.
- Multi-line displays: `displaymath` containing `aligned`.  `align*` only if `\intertext` or a
  footnote is needed.
- Diagrams: plain `tikz-cd` only (no `quiver` package; the `curve` and `between` styles are
  defined in the preamble):
  - curvature and spacing are the author's: keep each diagram's `bend left/right=...`,
    `curve={height=...}`, `shorten <=..., shorten >=...` and `between={...}{...}` options as
    written, and never normalize them;
  - the back arrows of a cube (as in Setup 2.20) are `dashed`, as quiver exports them, not
    `crossing over`.
- Every diagram has its q.uiver.app URL comment directly above `\begin{tikzcd}` (inside the
  `displaymath` or `equation`).
- Layout: `\begin{displaymath}`, then `\begin{tikzcd}` indented 4 spaces, then the diagram body
  indented 4 more (with the rule on tabs above: one tab per level).
- `\to`, not `\longrightarrow`.
- `\begin{aligned}`, not `\begin{align*}` (inside `displaymath`); `&&` for side alignments; start
  each new line with `\\&`.

## Maps and symbols

- Maps use `\colon`, written `f\colon Y \to X` (no space before `\colon`, one after).
- Set-builder notation uses a colon: `\{ p \in |S| : \ldots \}` (not `\mid` or `|`).
- Definitions use `:=` (not `\coloneq`).
- Primes in math: `f^\prime`, `f^{\prime\prime}` (not `f'`, `f''`).  The swap apostrophe after a
  tikz-cd label, as in `"label"'`, stays.
- Stars: `\mathbf{L}f^\ast`, `\mathbf{R}f_\ast` (not `^*`, `_*`); the same for horizontal
  composition `\beta \ast \alpha`.
- `\subseteq`, `\not\in`, `\leq`, `\geq`, `\cong`.
- Adjunctions: unit `\eta`, counit `\epsilon` (not `\varepsilon`).
- If `f_i\colon Y \to X`, write `\mathbf{R}(f_i)_\ast` (not `\mathbf{R}f_{i\ast}`), and similarly
  in like situations.

## Operators and fonts

- Named operators use `\operatorname{...}`: `\operatorname{Hom}`, `\operatorname{Supp}`,
  `\operatorname{Perf}`, `\operatorname{Spec}`, `D_{\operatorname{qc}}`, `D^b_{\operatorname{coh}}`.
- Internal Homs: on $D_{\operatorname{qc}}$, `\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}`;
  on $D$, `\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}`.
- Always brace font commands: `\mathbf{L}`, `\mathcal{O}_X`, `\mathcal{S}`, `\mathfrak{m}` (not
  `\mathbf L`, `\mathcal O`, `\mathcal S`, `\mathfrak m`).
- Words inside math use `\textrm{...}`, e.g. `X_{\textrm{\'{e}tale}}`,
  `\textrm{ is an isomorphism}`.
- `(p^{\prime})^\ast`, not `p^{\prime\ast}`, and similarly.
- `(`, not `\big(` and the like.

## Text

- Defined terms are in `\textbf{...}` (not `\emph{...}`).
- Abbreviations take a control space: `e.g.\ `, `i.e.\ `, `resp.\ `, `w.r.t.\ `, `loc.\ cit.`
- Quotation marks: `` `...' `` (no Unicode quotes, no `"`).
- Numerals in compound terms are in math: `$2$-category`, `$1$-morphism`, `$(2,1)$-category`.
- "if, and only if," and not "if and only if".
- "Let $x$, $y$, and $z$", not "let $x$, let $y$, and let $z$".
- Simple, plain English.
- Restrict the use of the semicolon.

## References

- Cross-references: `\Cref{...}` for statements, `\eqref{...}` for equations.
- Stacks Project: `\cite[\href{https://stacks.math.columbia.edu/tag/XXXX}{Tag XXXX}]{StacksProject}`.
