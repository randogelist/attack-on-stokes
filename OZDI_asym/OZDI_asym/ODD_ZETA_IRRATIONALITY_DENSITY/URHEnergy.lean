import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRational
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrefix
import Mathlib.Analysis.PSeries

/-!
# A single positive prefix estimate for three endpoints

A bound on every sufficiently large dyadic prefix can be enlarged to cover
the finitely many earlier ones. Constants are allowed to depend on the object.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

def energyTerm (c : ℕ → ℂ) (k : ℕ) : ℝ :=
  ((k:ℝ)+1) ^ (3/2:ℝ) * ‖c k‖ ^ 2

def Subpower (c : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (∑ k ∈ Finset.range (2^n), energyTerm c k) ≤ C * ((2:ℝ)^n)^ε

private theorem split_estimate (c : ℕ → ℂ) (t : ℝ) (k : ℕ) :
    ((k:ℝ)+1)^t * ‖c k‖ ≤ ((k:ℝ)+1)^(-(1/4-t)) * energyTerm c k +
      ((k:ℝ)+1)^(t-5/4) := by
  let x := (k:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  let A := x^(-(1/4-t)) * energyTerm c k
  let B := x^(t-5/4)
  have he : (x^t * ‖c k‖)^2 = A * B := by
    unfold A B energyTerm
    change (x^t * ‖c k‖)^2 = x^(-(1/4-t)) * (x^(3/2:ℝ) * ‖c k‖^2) * x^(t-5/4)
    have hpow : x^t * x^t = x^(-(1/4-t)) * x^(3/2:ℝ) * x^(t-5/4) := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      ring
    rw [mul_pow, pow_two (x^t), hpow]
    ring
  have hA : 0 ≤ A := by unfold A energyTerm; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  change x^t * ‖c k‖ ≤ A + B
  apply (sq_le_sq₀ (by positivity) (add_nonneg hA hB)).mp
  rw [he]
  nlinarith only [sq_nonneg A, sq_nonneg B, mul_nonneg hA hB]

theorem Subpower.moment {c : ℕ → ℂ} (h : Subpower c) {t : ℝ} (ht : t < 1/4) :
    Moment c t := by
  have h₁ := subpower_summable (u := energyTerm c)
    (fun k => by unfold energyTerm; positivity) h (sub_pos.mpr ht)
  have h₂ : Summable (fun k : ℕ => ((k:ℝ)+1)^(t-5/4)) := by
    have hs : Summable (fun k : ℕ => (k:ℝ)^(t-5/4)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  exact (h₁.add h₂).of_nonneg_of_le (fun _ => by positivity) (split_estimate c t)

theorem subpower_quarter {f : ℕ → ℂ} (h : Subpower (delta f)) : Quarter f :=
  (quarter_iff_weighted f).mpr fun _ _ ht => h.moment ht

theorem rh_of_diagonal_energy (h : Subpower diag) : RiemannHypothesis :=
  rh_of_rational_diagonal fun _ _ ht => h.moment ht

theorem primitive_grh_of_energy
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → Subpower (delta (samples χ.LFunction))) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        χ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  primitive_grh_of_quarter fun N _ χ hp => subpower_quarter (h N χ hp)

theorem universal_of_energy {ι : Type} (marked : ι → ℂ → Prop)
    {A : Type} (F : A → ℂ → ℂ)
    (hi : ∀ a, HasInverseSeries (F a))
    (hn : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    (hd : ∀ a (s : ℂ), 1/2 < s.re → s ≠ 1 → DifferentiableAt ℂ (F a) s)
    (cover : ∀ i s, marked i s → ∃ a b t,
      s ≠ 1 ∧ t ≠ 1 ∧ F a s = 0 ∧ F b t = 0 ∧ t.re = 1 - s.re)
    (h : ∀ a, Subpower (delta (samples (F a)))) :
    ∀ i s, marked i s → s.re = (1:ℝ)/2 :=
  universal_of_quarter marked F hi hn hd cover fun a => subpower_quarter (h a)

#print axioms Subpower.moment
#print axioms rh_of_diagonal_energy
#print axioms primitive_grh_of_energy
#print axioms universal_of_energy

end Secondgen.Admission.OddURH

end
