import CollatzDeltaOne.Positive.Windows.Peak.Moments
import CollatzDeltaOne.Positive.Windows.Eighth.Origins

/-!
Use a positive real multiplier up to 5^8. This allows rational upper
bounds for the eighth roots in the regular-word induction. The cubic
geometric estimate covers all stages, including the first short windows.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Eighth
open CollatzDeltaOne.Positive.Trimmed.Optimized.Cross
open CollatzDeltaOne.Positive.Trimmed.Optimized
open Filter Topology
open CollatzDeltaOne.Positive.TowardOne.Fan
open CollatzDeltaOne.Positive.TowardOne
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000
open CollatzDeltaOne.Positive.Effective

theorem early {i : ℕ} (hi : 2^77 ≤ i) :
    earlyCost i (i/7800000) ≤ 1 / (1000 * (5:ℝ)^8) := by
  let L := i/7800000
  have hl : 2^54 ≤ L :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 7800000)).mpr
      (le_trans (by decide : (2:ℕ)^54 * 7800000 ≤ 2^77) hi)
  have hu : (i:ℝ)+1 ≤ 7800000*((L:ℝ)+1) := by
    have hh : i < (L+1)*7800000 := (Nat.div_lt_iff_lt_mul
      (by decide : 0 < 7800000)).mp (Nat.lt_succ_self L)
    rw [mul_comm]
    exact_mod_cast (show i+1 ≤ (L+1)*7800000 from hh)
  have hb := (geom_bound 3 (by norm_num : (0:ℝ) < 121/128) (by norm_num)).2 L
  have hL : (2:ℝ)^54 ≤ (L:ℝ)+1 :=
    (show (2:ℝ)^54 ≤ (L:ℝ) by exact_mod_cast hl).trans (by linarith)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((L:ℝ)+1)^2)
  calc
    _ ≤ ((L:ℝ)+1)^2 * (7800000*((L:ℝ)+1)*(3/2)*(121/128)^L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu (by norm_num)) (by positivity)) (by positivity)
    _ = (7800000*(3/2)) * (((L:ℝ)+1)^3 * (121/128)^L) := by ring
    _ ≤ 7800000*(3/2) * geom 3 (121/128) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ ((2:ℝ)^54)^2 * (1 / (1000 * (5:ℝ)^8)) := by
      norm_num [geom,ConditionalClosure.Reciprocal20.expConstant,Nat.factorial]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL 2) (by positivity)

private theorem few {g m : ℕ} {P : Charge g} {A B M : ℝ} (hM : 0 < M) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 77 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (win : ∀ i : ℕ, 2^m ≤ i → Estimate P (i/7800000) A B)
    (early : ∀ i : ℕ, 2^m ≤ i → earlyCost i (i/7800000) ≤ 1 / (1000 * M))
    (avg : meanCost P A B ≤ 917 / (1000 * M))
    {i n h t j : ℕ} {z : Res h}
    (hi : 2^m ≤ i) (hn : n = 199*i/250)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < 1600) :
    (∑ w ∈ S, prodDamp h z t j w) ≤ 989 / (1000 * M) * 4^n := by
  have hmin : 2^77 ≤ i := (Nat.pow_le_pow_right (by decide) hm).trans hi
  have he := early i hi
  have hsum : (14/13) * (earlyCost i (i/7800000) + meanCost P A B) ≤ 989 / (1000 * M) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add he avg)
      (by positivity)) ?_
    field_simp <;> norm_num <;> ring_nf
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ 4^n))
  rw [mul_assoc]
  have hfit : 22400*(i/7800000+1) + 23*(i+1)/29 + (g+1) ≤ n := by omega
  refine branches (L := i/7800000) (r := i) (M := 1600) (g := g) hfit (by decide) S
    (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
    (fun w _ => red_chain z hij (pc w) ht)
    (fun w _ => red_centered z hij t (pc w) n) ?_ ?_
    (fun w => prodDamp h z t j w) (fun w _ => prodDamp_nonneg h z t j w) ?_
  · intro w hmem u hu
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w hmem) hu
  · intro w hmem
    refine (red_large z hij t (pc w) n).trans (le_trans ?_ (hs w hmem).le)
    unfold lowCount
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk, hnorm⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hk, ?_⟩
    simpa only [pairPhase, sum_pc, phaseAt] using hnorm
  · intro u hu T hT he
    refine charged_origin (P := P) (r := i) (g := g) hg (win i hi) hA hB T
      (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
      (fun _ _ _ he => red_history z t j he)
      (fun w _ => red_chain z hij (pc w) ht)
      (fun w _ => red_centered z hij t (pc w) n) ?_ hu he _
      (fun w _ => prodDamp_le_one h z t j w) (fun w _ _ hv => prod_window z hij t w hv)
    intro w hmem a ha
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w (hT hmem)) ha

theorem charged_attenuation {g m : ℕ} {P : Charge g} {A B M : ℝ} (hM : 0 < M) (hmax : M ≤ 5^8) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 77 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (win : ∀ i : ℕ, 2^m ≤ i → Estimate P (i/7800000) A B)
    (early : ∀ i : ℕ, 2^m ≤ i → earlyCost i (i/7800000) ≤ 1 / (1000 * M))
    (avg : meanCost P A B ≤ 917 / (1000 * M)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        M * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  intro i n h hi hn z hz t j hij ht S hw
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < 1600
  let F := fun w : Word (2*n) => prodDamp h z t j w
  let U := S.filter p
  have hq : (1:ℝ) / (1000 * 5^8) ≤ 1 / (1000 * M) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hmax (by norm_num))
  have ha : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * (1 / (1000 * M)) :=
    (sum_prodDamp_many h z t j n 1600 pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left (Peak.quota_eight.trans hq) (by positivity))
  have hf : (∑ w ∈ U, F w) ≤ 989 / (1000 * M) * 4^n :=
    few (P := P) hM hg htop hm hA hB win early avg hi hn hz hij ht U (fun w h' => hw w (mem_filter.mp h').1)
      (fun _ h' => (mem_filter.mp h').2)
  change M * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf ha)
    (by positivity : (0:ℝ) ≤ M)).trans_eq ?_
  field_simp <;> ring

theorem attenuation_from {g m : ℕ} {A B M : ℝ} (hM : 0 < M) (hmax : M ≤ 5^8) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 77 ≤ m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (win : ∀ i : ℕ, 2^m ≤ i → MiddleEstimate g (i/7800000) A B)
    (early : ∀ i : ℕ, 2^m ≤ i → earlyCost i (i/7800000) ≤ 1 / (1000 * M))
    (avg : averageCost g A B ≤ 917 / (1000 * M)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        M * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  exact charged_attenuation (P := plainCharge g) hM hmax hg htop hm hA hB win early avg

theorem attenuation {g m K : ℕ} {M : ℝ} (hK : 0 < K) (hM : 0 < M) (hmax : M ≤ 5^8) (hg : 2 ≤ g) (htop : g ≤ 109)
    (hm : 77 ≤ m)
    (hlen : (K*(2*2^(2*g-3)))^2 ≤ 3*(2^m/7800000))
    (avg : Peak.peakCost g K ≤ 917 / (1000 * M)) :
    ∀ i n h : ℕ, 2^m ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        M * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n := by
  refine attenuation_from (A := ((K:ℝ)+1) / ((K:ℝ) * ((2^(2*g-3):ℕ):ℝ))) (B := 2)
    hM hmax hg htop hm (by positivity) (by norm_num) ?_ ?_ avg
  · intro i hi
    exact Peak.peak_estimate hK hg (hlen.trans (Nat.mul_le_mul_left 3 (Nat.div_le_div_right hi)))
  · intro i hi
    exact (early ((Nat.pow_le_pow_right (by decide) hm).trans hi)).trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hmax (by norm_num)))

end CollatzDeltaOne.Positive.Windows.Eighth
end
