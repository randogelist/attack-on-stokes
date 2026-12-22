import URHCXReciprocal.Spine.Cubic
import URHCXReciprocal.Spine.Packet
import URHCXSpine.Spine.Tower

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal

/-!
Two entrances to the first nonabelian field. The integer entrance uses
the Mellin argument. The general packet entrance uses coefficient growth.
The assumed zeta factorization records zeta_E = zeta_A * F^2 in orders.
-/

def CubicFactorization (T : Tower) (H : Row) : Prop :=
  ∀ z, Right z →
    (T.E 1).zeros z = (T.A 1).zeros z + 2 * H.zeros z

theorem first_iff_character {T : Tower} {H : Row}
    (factor : CubicFactorization T H) (cx1 : CX_ARITHMETIC_CI_RUN) :
    (T.E 1).Clear ↔ H.Clear := by
  have ab := stage1 T cx1 1
  constructor
  · intro field z hz
    have e := field z hz
    rw [factor z hz] at e
    omega
  · intro chi z hz
    simp only [factor z hz, ab z hz, chi z hz, mul_zero, add_zero]

/-- External Mellin obligations for the true cubic row. The first is the
contrapositive of the Landau step after interpolation. The second requires
the logarithm bounds and contour shift. Neither is supplied by CX_1. -/
structure CubicMellin (B H : Row) : Prop where
  obstruction : B.Clear → ∀ z, Right z → 0 < H.zeros z →
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
      (m : ℝ)^((6 : ℝ)+δ) < signedGap m
  regular : B.Clear → H.Clear → CubicEnvelope

theorem first_of_integer {T : Tower} {H : Row}
    (factor : CubicFactorization T H)
    (obstruction : (T.A 1).Clear → ∀ z, Right z → 0 < H.zeros z →
      ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
        (m : ℝ)^((6 : ℝ)+δ) < signedGap m)
    (cx1 : CX_ARITHMETIC_CI_RUN) (test : CX_CubicReciprocal) :
    (T.E 1).Clear := by
  apply (first_iff_character factor cx1).mpr
  intro z hz
  by_contra hn
  obtain ⟨δ, hδ, large⟩ :=
    obstruction (stage1 T cx1 1) z hz (Nat.pos_of_ne_zero hn)
  obtain ⟨M, bound⟩ := cubic_envelope_iff.mp test δ hδ
  obtain ⟨m, hm, bad⟩ := large M
  exact (not_lt_of_ge (bound m hm)) bad

theorem cubic_iff_first {T : Tower} {H : Row}
    (factor : CubicFactorization T H)
    (analytic : CubicMellin (T.A 1) H) (cx1 : CX_ARITHMETIC_CI_RUN) :
    CX_CubicReciprocal ↔ (T.E 1).Clear := by
  refine ⟨first_of_integer factor analytic.obstruction cx1, ?_⟩
  intro field
  exact cubic_envelope_iff.mpr
    (analytic.regular (stage1 T cx1 1) ((first_iff_character factor cx1).mp field))

theorem first_of_packet {T : Tower} {H : Row} {rows : ℕ → Test}
    (factor : CubicFactorization T H) (i : ℕ) (code : ℕ → ℤ × ℤ)
    (row : rows i = cubicTest (T.A 1) H code)
    (detect : Detects (rows i))
    (cx1 : CX_ARITHMETIC_CI_RUN) (packet : CX_REC rows) :
    (T.E 1).Clear := by
  apply (first_iff_character factor cx1).mpr
  apply clear_of_noZero (F := H)
  intro z hz
  have h := packet_order_at i detect packet z hz
  rw [row] at h
  change H.order z ≤ (T.A 1).order z at h
  exact h.trans (le_of_eq ((stage1 T cx1 1).unitOn z hz))

end URHCXSpine.Reciprocal
end
