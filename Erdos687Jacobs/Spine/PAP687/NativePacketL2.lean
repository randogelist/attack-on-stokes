import Spine.PAP687.NativePacketParseval

/-!
PAP-687 prelean: quantitative coefficient-energy consequence of
native Dirichlet packet Parseval.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Parseval energy of the native packet. -/
def nativePacketEnergy
    {I : Type*} (q : ℕ) (S : Finset I)
    (e : I → ZMod q) (u : I → ℂ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, ‖nativePacket q S e u χ‖ ^ 2

/-- Native packet Parseval gives the exact character energy. -/
theorem nativePacketEnergy_eq
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j) :
    nativePacketEnergy q S e u =
      (q.totient : ℝ) * ∑ i ∈ S, ‖u i‖ ^ 2 :=
  nativePacket_parseval q S e u hunit hinj

/-- The normalized character packet has exactly the input L2 energy. -/
theorem nativePacket_normalizedEnergy_eq
    {I : Type*} [DecidableEq I] (q : ℕ) [NeZero q]
    (S : Finset I) (e : I → ZMod q) (u : I → ℂ)
    (hunit : ∀ i ∈ S, IsUnit (e i))
    (hinj : ∀ i ∈ S, ∀ j ∈ S, e i = e j → i = j) :
    (q.totient : ℝ)⁻¹ * nativePacketEnergy q S e u =
      ∑ i ∈ S, ‖u i‖ ^ 2 := by
  rw [nativePacketEnergy_eq q S e u hunit hinj]
  have hpos : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.ne q)
  field_simp

end Erdos687Jacobs.Spine.PAP687
