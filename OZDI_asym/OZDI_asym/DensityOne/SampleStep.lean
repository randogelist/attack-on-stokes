import OZDI_asym.DensityOne.GapSamples

/-!
# Keep either genuine zeros or well separated small derivative values

For m+1 columns we start with m+1 zeros or (m+1)^2 small values.
If fewer than m gaps yield a zero, at least m² gaps supply separated
samples. In particular no positive lower bound on the spacing of
Rolle zeros is required.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

def SampleSet (m : ℕ) (g : ℝ → ℝ) (Z : Finset ℝ) (L E d : ℝ) : Prop :=
  (∀ x ∈ Z, x ∈ Set.Icc (0 : ℝ) L) ∧ (∀ x ∈ Z, |g x| ≤ E) ∧
  m ≤ Z.card ∧ (E = 0 ∨ (m ^ 2 ≤ Z.card ∧ apart Z d))

theorem sample_step {m : ℕ} {f g w : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt (fun y => w y * f y) (w x * g x) x)
    {Z : Finset ℝ} {L E d B : ℝ} (hdp : 0 < d) (he : 0 ≤ E)
    (hb : 1 ≤ B) (hgap : 4 ≤ B * d)
    (hw : ∀ x ∈ Set.Icc (0 : ℝ) L, 1 ≤ w x ∧ w x ≤ B)
    (hz : SampleSet (m+1) f Z L E d) :
    ∃ (Y : Finset ℝ) (E' : ℝ), 0 ≤ E' ∧ E' ≤ E * B^2 ∧
      SampleSet m g Y L E' (d/4) := by
  obtain ⟨hl, hv, hc, hmode⟩ := hz
  have hb0 := zero_le_one.trans hb
  have hv' (x : ℝ) (hx : x ∈ Z) : |w x * f x| ≤ B * E := by
    obtain ⟨h1, h2⟩ := hw _ (hl _ hx)
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans h1)]
    exact mul_le_mul h2 (hv _ hx) (abs_nonneg _) hb0
  have hsep : B * E = 0 ∨ apart Z d := by
    rcases hmode with h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr h.2
  obtain ⟨A, Y, hk, ha, hy, hdy, hzero⟩ :=
    gap_samples _ _ hd Z hdp (mul_nonneg hb0 he) hl hv' hsep
  by_cases hm : m ≤ A.card
  · refine ⟨A, 0, le_rfl, mul_nonneg he (sq_nonneg _), fun x hx => (ha x hx).1,
      ?_, hm, Or.inl rfl⟩
    intro x hx
    obtain ⟨hx', hh⟩ := ha x hx
    have hw0 : 0 < w x := zero_lt_one.trans_le (hw x hx').1
    rw [(mul_eq_zero.mp hh).resolve_left hw0.ne', abs_zero]
  · have hm2 : m ^ 2 ≤ Y.card := by
      rcases hmode with h | ⟨h, _⟩
      · rw [hzero (by rw [h, mul_zero]), Finset.card_empty] at hk
        omega
      · nlinarith
    have hm1 : m ≤ Y.card := by
      by_cases h : m = 0
      · omega
      exact (le_self_pow₀ (Nat.pos_of_ne_zero h) (by decide : (2 : ℕ) ≠ 0)).trans hm2
    refine ⟨Y, E * B^2, mul_nonneg he (sq_nonneg _), le_rfl, fun x hx => (hy x hx).1,
      ?_, hm1, Or.inr ⟨hm2, hdy⟩⟩
    intro x hx
    obtain ⟨hx', hxy⟩ := hy x hx
    have hw1 := (hw x hx').1
    calc
      _ ≤ w x * |g x| := le_mul_of_one_le_left (abs_nonneg _) hw1
      _ = |w x * g x| := by rw [abs_mul, abs_of_nonneg (zero_le_one.trans hw1)]
      _ ≤ 4 * (B * E) / d := hxy
      _ ≤ E * B ^ 2 := by
        apply (div_le_iff₀ hdp).mpr
        exact (mul_le_mul_of_nonneg_right hgap (mul_nonneg hb0 he)).trans_eq (by ring)

end Secondgen.Admission.OZDIAsym.DensityOne

end
