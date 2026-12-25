import Mo152672.Main

/-!
# S01 — compact exhaustion interface

This module records the exact exhaustion data needed by the local
Sobolev approximation argument. It deliberately separates the existence
proof from the data contract; no existence axiom is introduced.
-/

namespace OMA.S_mo_152672.Spine

open Set

variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An exhaustion by compact subsets, cofinal among compact subsets of Ω. -/
structure CompactExhaustion (Ω : Set (E d)) where
  carrier : ℕ → Set (E d)
  compact_carrier : ∀ n, IsCompact (carrier n)
  inside : ∀ n, carrier n ⊆ Ω
  monotone : Monotone carrier
  cofinal : ∀ V, IsCompact V → V ⊆ Ω →
    ∃ n, V ⊆ carrier n

/-- A compact exhaustion also covers Ω, by testing singleton compact sets. -/
theorem CompactExhaustion.covers
    {Ω : Set (E d)} (K : CompactExhaustion Ω) :
    (⋃ n : ℕ, K.carrier n) = Ω := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact K.inside n hn
  · intro hx
    have hV : IsCompact ({x} : Set (E d)) := isCompact_singleton
    obtain ⟨n, hn⟩ := K.cofinal {x} hV (by simpa using hx)
    exact Set.mem_iUnion.mpr ⟨n, hn (by simp)⟩

end OMA.S_mo_152672.Spine
