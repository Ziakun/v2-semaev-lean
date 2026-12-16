/- Compatibility shim for Mathlib 16edf57de79, which predates `IsConcreteLE`
   (newer Mathlib: `Mathlib/Basic/SetLike/Basic.lean`, Apache-2.0, Mathlib contributors).
   Here the lemmas are stated for `SetLike` types (whose order is set inclusion). -/
module

public import Mathlib.Data.SetLike.Basic
public import Mathlib.Basic.SetLike.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

public section

-- The `IsConcreteLE` API is now in Mathlib (`Mathlib.Basic.SetLike.Basic`).
