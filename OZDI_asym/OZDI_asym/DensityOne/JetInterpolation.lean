import OZDI_asym.DensityOne.JetDerivative
import OZDI_asym.DensityOne.JetRecover
import OZDI_asym.DensityOne.JetScale
import OZDI_asym.DensityOne.SampleStep

/-!
# Quantitative interpolation of the exponential polynomial on a jet grid

A derivative step costs two powers of B for the sample errors and
s + 5 powers for recovering the coefficients. The gap condition reserves
one factor of four per derivative. The zero case uses no spacing.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem interpolate_aux {s : ℕ} (hs : 16 ≤ s) (m : ℕ) :
    ∀ (S : Finset Index), S.card = m → stair S → S.card ≤ s →
      (∀ j ∈ S, j.1 < s ∧ j.2 < s) →
      ∀ (a : Index → ℝ) (Z : Finset ℝ) (E d : ℝ), 0 ≤ E → 0 < d →
      (4 : ℝ)^m ≤ jetBudget s * d → SampleSet m (jetForm S a) Z s E d →
      ∀ j ∈ S, |a j| ≤ E * jetBudget s ^ ((s+7)*m) := by
  classical
  let B := jetBudget s
  have hb : 2 + (s : ℝ) ≤ B := (jet_budget hs).1
  have hb1 : 1 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hb0 := zero_le_one.trans hb1
  induction m with
  | zero =>
    intro S hcard _ _ _ a Z E d _ _ _ _ j hj
    exact False.elim ((Finset.card_pos.mpr ⟨j, hj⟩).ne' hcard)
  | succ m ih =>
    intro S hcard hst hsz hidx a Z E d he hd hgap hsample
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj, htop⟩ := Finset.exists_max_image S Prod.snd hS
    let T := S.erase j
    let b := lowerRow S a j.1
    have ht : T.card = m := by
      unfold T
      rw [Finset.card_erase_of_mem hj, hcard, Nat.add_sub_cancel]
    have htd : T.card ≤ s := (Finset.card_erase_le).trans hsz
    have htx (i : Index) (hi : i ∈ T) := hidx i (Finset.mem_of_mem_erase hi)
    have hw (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) s) :
        1 ≤ Real.exp (rate j.1 * x) ∧ Real.exp (rate j.1 * x) ≤ B :=
      (jet_atom_bounds hs j (hidx j hj).1 (hidx j hj).2 x hx).1
    have h4 : 4 ≤ B * d := by
      refine le_trans ?_ hgap
      simpa only [pow_one] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos m : 1 ≤ m+1)
    have hnext : (4 : ℝ)^m ≤ B * (d / 4) := by
      rw [pow_succ] at hgap
      change (4 : ℝ)^m * 4 ≤ B * d at hgap
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr hgap
    obtain ⟨Y, E', he', heB, hh⟩ := sample_step (m := m) (f := jetForm S a) (w := fun x => Real.exp (rate j.1 * x))
      (g := jetForm T b) (jet_derivative S a j hj htop hst) hd he hb1 h4 hw hsample
    let D := E * B ^ 2 * B ^ ((s+7)*m)
    have hd0 : 0 ≤ D := mul_nonneg (mul_nonneg he (sq_nonneg _)) (pow_nonneg hb0 _)
    have hed : E ≤ D := (le_mul_of_one_le_right he (one_le_pow₀ hb1 : 1 ≤ B^2)).trans
      (le_mul_of_one_le_right (mul_nonneg he (sq_nonneg _)) (one_le_pow₀ hb1))
    have hr (k : Index) (hk : k ∈ T) : |b k| ≤ D :=
      (ih T ht (stair_erase j htop hst) htd htx b Y E' (d/4) he' (by positivity)
        hnext hh k hk).trans (mul_le_mul_of_nonneg_right heB (pow_nonneg hb0 _))
    obtain ⟨x, hx⟩ := Finset.card_pos.mp ((Nat.succ_pos m).trans_le hsample.2.2.1)
    have hat (k : Index) (hk : k ∈ S) :=
      (jet_atom_bounds hs k (hidx k hk).1 (hidx k hk).2 x (hsample.1 x hx)).2
    intro k hk
    have h := jet_recover S a j hj htop hst (by omega : 8 ≤ s) hsz (hidx j hj).2 hb hd0
      (fun i hi => (hat i hi).1) (hat j hj).2 ((hsample.2.1 x hx).trans hed) hr k hk
    calc
      _ ≤ D * B ^ (s + 5) := h
      _ = E * B ^ ((s+7)*(m+1)) := by
        unfold D
        rw [show (s+7)*(m+1) = 2 + (s+7)*m + (s+5) by ring,
          pow_add B (2 + (s+7)*m) (s+5), pow_add B 2 ((s+7)*m)]
        ring

/-- At most the square of the dimension many separated samples suffice
for the real prime estimate. The statement includes the empty grid. -/
theorem jet_interpolation {s : ℕ} (hs : 16 ≤ s) (S : Finset Index) (hst : stair S)
    (hcard : S.card ≤ s) (hidx : ∀ j ∈ S, j.1 < s ∧ j.2 < s)
    (a : Index → ℝ) (Z : Finset ℝ) (hz : S.card ^ 2 ≤ Z.card)
    (hsep : apart Z (1 / (s : ℝ))) (hx : ∀ x ∈ Z, x ∈ Set.Icc (0:ℝ) s)
    {E : ℝ} (he : 0 ≤ E) (hv : ∀ x ∈ Z, |jetForm S a x| ≤ E) :
    ∀ j ∈ S, |a j| ≤ E * Real.exp ((s : ℝ)^5 / 2) := by
  obtain ⟨hb, hg, hcost⟩ := jet_budget hs
  have hb1 : 1 ≤ jetBudget s := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hs0 : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : S.card ≤ Z.card := by
    by_cases h : S.card = 0
    · omega
    exact (le_self_pow₀ (Nat.pos_of_ne_zero h) (by decide : (2 : ℕ) ≠ 0)).trans hz
  have h := interpolate_aux hs S.card S rfl hst hcard hidx a Z E (1 / (s : ℝ)) he
    (by positivity) ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hcard).trans hg)
    ⟨hx, hv, hc, Or.inr ⟨hz, hsep⟩⟩
  exact fun j hj => (h j hj).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ hb1 (Nat.mul_le_mul_left (s+7) hcard)).trans hcost) he)

end Secondgen.Admission.OZDIAsym.DensityOne

end
