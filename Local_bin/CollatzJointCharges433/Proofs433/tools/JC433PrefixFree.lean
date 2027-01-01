/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic

/-! Lean 4.33 backport of the definition used in the interval proof.
Source: Mathlib.InformationTheory.Coding.PrefixFree at
065356127b1dc0016f66b7283ce0ce2c4055aa55. Only the predicate is needed. -/

@[expose] public section
namespace InformationTheory
variable {α : Type*}

/-- A set of words is prefix-free if two words in the set cannot be distinct when one is a prefix
of the other. -/
def IsPrefixFree (S : Set (List α)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x <+: y → x = y

end InformationTheory
