/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WeakApprox
import FourierMukai.Tags.Attribute

/-!
# The tags of the library `WeakApprox`

Prints the tags (`@[paper KEY "label"]`, `FourierMukai/Tags/Attribute.lean`) of the declarations
of the library `WeakApprox` and of what it imports.  `scripts/tags.py` runs this file and compares
its output with the labels of the sources registered in `sources.toml`.  The file is not imported
by the root of the library.
-/

#paper_tags
