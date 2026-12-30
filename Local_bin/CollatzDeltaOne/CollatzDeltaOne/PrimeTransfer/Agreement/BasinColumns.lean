import CollatzDeltaOne.PrimeTransfer.Agreement.PrimeFrame

/-! A column can be certified by mergers without certifying termination. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Agreement
open Finset CollatzAP
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

def bit (n : ℕ) : ℝ := if hit n then 1 else 0
def ratio (X q : ℕ) : ℝ := dot X bit (col q) / X

lemma bit_sum (X : ℕ) : ∑ n ∈ Icc 1 X, bit n = (X : ℝ) * share X := by
  by_cases hx : X = 0
  · simp [hx]
  have hx' : (X:ℝ) ≠ 0 := by exact_mod_cast hx
  rw [share, ← hits_count, mul_div_cancel₀ _ hx']
  change _ = (((Icc 1 X).filter hit).card : ℝ)
  rw [card_filter]
  push_cast
  simp [bit]

theorem dispersion {X : ℕ} {Q : Finset ℕ} (hX : 0 < X) (hg : grid X Q) :
    ∑ q ∈ Q, weight q * (ratio X q - share X)^2 ≤ share X * (1 - share X) := by
  let f (n : ℕ) := bit n - share X
  have hx : (X:ℝ) ≠ 0 := by positivity
  have h (q : ℕ) (hq : q ∈ Q) :
      dot X f (axis q) = (X : ℝ) * (ratio X q - share X) := by
    obtain ⟨hl,hd⟩ := hg.1 q hq
    have ax := axis_sum (by omega : 0 < q) hd
    rw [dot]
    simp only [f, sub_mul, sum_sub_distrib, ← mul_sum, ax, mul_zero, sub_zero]
    rw [ratio, mul_sub, mul_div_cancel₀ _ hx]
    simp only [axis, mul_sub, mul_one, sum_sub_distrib, bit_sum, dot]
  have b := bessel hg f (fun q => ratio X q - share X) h
  have he (n : ℕ) : f n * f n = (1 - 2*share X) * bit n + (share X)^2 := by
    dsimp [f, bit]
    split <;> ring
  have hv : dot X f f = (X:ℝ) * (share X * (1 - share X)) := by
    simp only [dot, he, sum_add_distrib, ← mul_sum, bit_sum, sum_const,
      nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  rw [hv] at b
  exact le_of_mul_le_mul_left b (by positivity : 0 < (X:ℝ))

/-- The selected multiples have one common component. The component may
change with q. Each meeting only uses a finite number of shortcut steps. -/
def Cluster (X q : ℕ) (ε : ℝ) : Prop :=
  ∃ (y : ℕ) (S : Finset ℕ), S ⊆ Icc 1 X ∧
    (∀ n ∈ S, q ∣ n ∧ Meets n y) ∧ (1 - ε) * X ≤ (q : ℝ) * S.card

lemma cluster_bias {X q : ℕ} {ε : ℝ} (hx : 0 < X) (hq : 1 < q)
    (hd : q ∣ X) (hc : Cluster X q ε) :
    ratio X q ≤ ε ∨ 1 - ε ≤ ratio X q := by
  obtain ⟨y,S,hs,hh,hc⟩ := hc
  have hp : (0:ℝ) < X := by positivity
  have nn (n : ℕ) : 0 ≤ col q n := by unfold col; split <;> positivity
  have lo (n : ℕ) : 0 ≤ bit n * col q n := by
    unfold bit
    split <;> simp [nn]
  have hi (n : ℕ) : 0 ≤ col q n - bit n * col q n := by
    unfold bit
    split <;> simp [nn]
  have cert (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (he : ∀ n ∈ S, f n = (q:ℝ)) :
      (1-ε)*X ≤ ∑ n ∈ Icc 1 X, f n := by
    refine le_trans hc ?_
    have h := sum_le_sum_of_subset_of_nonneg hs (f := f) (fun i _ _ => hf i)
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_comm] at h
    exact h
  by_cases hy : Terminates y
  · right
    apply (le_div_iff₀ hp).mpr
    apply cert _ lo
    intro n hn
    obtain ⟨hdn,hm⟩ := hh n hn
    have hhit : hit n := ⟨(mem_Icc.mp (hs hn)).1,
      (CollatzDensity.terminates_iff_ordinary n).mp (terminates_of_meets hm hy)⟩
    simp [bit, hhit, col, hdn]
  · left
    have he (n : ℕ) (hn : n ∈ S) : col q n - bit n * col q n = (q:ℝ) := by
      obtain ⟨hdn,hm⟩ := hh n hn
      have hno : ¬hit n := fun h => hy (terminates_of_meets (meets_symm hm)
        ((CollatzDensity.terminates_iff_ordinary n).mpr h.2))
      simp [bit, hno, col, hdn]
    have h := cert _ hi he
    rw [sum_sub_distrib, col_sum (by omega : 0 < q) hd] at h
    rw [ratio, div_le_iff₀ hp, dot]
    linarith

theorem obstruction {X : ℕ} {Q : Finset ℕ} {ε a : ℝ} (hX : 0 < X)
    (hg : grid X Q) (hc : ∀ q ∈ Q, Cluster X q ε)
    (ha : 0 ≤ a) (hl : ε+a ≤ share X) (hu : share X ≤ 1-ε-a) :
    mass Q * a^2 ≤ share X * (1 - share X) := by
  refine le_trans ?_ (dispersion hX hg)
  rw [mass, sum_mul]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,hd⟩ := hg.1 q hq
  have hpos : (1:ℝ) < q := by exact_mod_cast hp
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr hpos.le))
  rcases cluster_bias hX hp hd (hc q hq) with h|h
  · have hh : a ≤ -(ratio X q - share X) := by linarith
    simpa only [neg_sq] using pow_le_pow_left₀ ha hh 2
  · exact pow_le_pow_left₀ ha (by linarith) 2

#print axioms dispersion
#print axioms obstruction
end CollatzDeltaOne.PrimeTransfer.Agreement
end
