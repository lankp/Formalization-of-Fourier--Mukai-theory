/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Elab.Command

/-!
# The `paper` attribute: tags of the results of the sources

Every result of a source (a paper, a book) that is formalized in this repository is tagged on
its declaration, as Mathlib tags results of the Stacks Project with `@[stacks 09IT]`:

```
@[paper GL26 "lem:morph_adj"]
theorem mateEquiv_eq_tfae ...

@[paper GL26 "lem:morph_adj" "for functors, with (4)"]
theorem mate_eq_tfae ...

@[paper ST01 "2.10"]
theorem isEquivalence_twist ...
```

The first argument is the key of the source in `sources.toml`; the second is the TeX label of the
result in the source (its number, for a source whose TeX is not in `manuscripts/`); the optional
third names a part of the result or a variant of it.  The tag of the result is `<key>:<label>`.

## Main definitions

* `RelativeFM.Tags.PaperTag`: a tag on a declaration.
* `RelativeFM.Tags.paperTagExt`: the environment extension that stores the tags.
* The attribute `paper`: records the tag of the declaration.
* The command `#paper_tags` (or `#paper_tags GL26`, for one source): prints the tags of the
  environment, one per line, as `key`, `label`, `part` (`-` when there is none) and the name of
  the declaration, separated by tabs.  `scripts/tags.py` reads this output.  `#paper_tags!` prints
  under each tag the docstring of its declaration.

## Implementation notes

* Modelled on Mathlib's `Mathlib/Tactic/CrossRefAttribute.lean` (`@[stacks …]`): a
  `SimplePersistentEnvExtension` and a builtin attribute.  Unlike Mathlib's, the attribute does
  not rewrite the docstring of the declaration (applied before elaboration, its addition is
  replaced by the docstring written in the source; afterwards a docstring cannot be changed):
  the docstring states the number and the label itself, and `#paper_tags!` prints it with the
  tag.
* Conventions for the third argument (`CLAUDE.md`, principle 7; checked by `scripts/tags.py`):
  no third argument, or one of the form `"(2)"` (in parentheses: a part of the statement as
  printed), marks the declaration that carries the statement as printed, and there is exactly
  one such declaration for each tag and part; any other string (`"general form"`,
  `"for functors"`) marks a variant, of which there may be several.
* The key is not checked against `sources.toml` here; `scripts/tags.py` does it, with the
  labels.

## Tags

attribute, tag, cross-reference
-/

open Lean Elab Command

namespace RelativeFM.Tags

/-- A tag: the declaration `declName` carries the result `label` of the source `key`; `part` is
empty, or names a part of the result or a variant of it. -/
structure PaperTag where
  /-- The declaration that carries the tag. -/
  declName : Name
  /-- The key of the source in `sources.toml`. -/
  key : String
  /-- The TeX label of the result in the source, or its number. -/
  label : String
  /-- A part of the result (`"(2)"`) or a variant of it (`"general form"`); empty for the
  statement as printed. -/
  part : String
  deriving BEq, Hashable, Inhabited

/-- The environment extension that stores the tags.  As in Mathlib's `tagExt`, `addImportedFn`
keeps the imported arrays as they are. -/
initialize paperTagExt : SimplePersistentEnvExtension PaperTag (Array (Array PaperTag)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun tags => tags
    addEntryFn := fun tags _ => tags
  }

/-- Record the tag of the declaration. -/
def addPaperTag (declName : Name) (key label part : String) : CoreM Unit := do
  if label.isEmpty then throwError "the label of a tag is not empty"
  if (label ++ part).any (fun c => c == '\t' || c == '\n') || part == "-" then
    throwError "a tag contains no tab and no line break, and its part is not \"-\""
  modifyEnv (paperTagExt.addEntry · { declName, key, label, part })

/-- `@[paper KEY "label"]`, or `@[paper KEY "label" "part or variant"]`: the declaration carries
the result `label` of the source `KEY` of `sources.toml`.  See the module docstring of
`FourierMukai/Tags/Attribute.lean`. -/
syntax (name := paperTag) &"paper" ppSpace ident ppSpace str (ppSpace str)? : attr

initialize registerBuiltinAttribute {
  name := `paperTag
  descr := "Tag a declaration with a result of a source registered in sources.toml."
  add := fun declName stx _ => do
    match stx with
    | `(attr| paper $key:ident $label:str $[$part:str]?) =>
      addPaperTag declName key.getId.toString label.getString
        ((part.map (·.getString)).getD "")
    | _ => throwUnsupportedSyntax
}

/-- The line of a tag in the output of `#paper_tags`: key, label, part (`-` when there is none)
and declaration, separated by tabs. -/
def PaperTag.line (t : PaperTag) : String :=
  "\t".intercalate [t.key, t.label, if t.part.isEmpty then "-" else t.part, t.declName.toString]

/-- The tags of the environment, sorted by key, label, part and declaration. -/
def paperTags (env : Environment) : Array PaperTag :=
  let tags := PersistentEnvExtension.getState paperTagExt env
  (tags.2.flatten.appendList tags.1).qsort fun a b => a.line < b.line

/-- `#paper_tags` prints the tags of the environment, one per line: key, label, part (`-` when
there is none) and declaration, separated by tabs.  `#paper_tags GL26` prints those of one
source.  With `!`, the docstring of each declaration is printed under its tag, each line after
`  | `. -/
elab (name := paperTagsCmd) "#paper_tags" doc:("!")? key:(ppSpace ident)? : command => do
  let env ← getEnv
  let key? := key.map (·.getId.toString)
  let tags := (paperTags env).filter fun t => key?.all (· == t.key)
  let mut lines := #[s!"paper tags: {tags.size}"]
  for t in tags do
    lines := lines.push t.line
    if doc.isSome then
      if let some d ← findDocString? env t.declName then
        lines := lines ++ (d.trimAscii.toString.splitOn "\n").map ("  | " ++ ·)
  logInfo <| "\n".intercalate lines.toList

end RelativeFM.Tags
