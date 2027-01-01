import CollatzDeltaOne.Positive.Windows.Dyadic.Deep

/-!
Induct on word length. At shallow origins a single contraction
pays for the small decrease in remaining weight. At deep origins
use the block estimate, with the old short-word bound below the
length needed to expose the whole block.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Dyadic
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


open Eighth

private theorem scale {e p : ℕ} (h : 8*e ≤ p) : (2:ℝ)^e ≤ (root 2)^p := by
  apply (pow_le_pow_iff_left₀ (by positivity) (pow_nonneg (root_nonneg _) _)
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [eighth_pow (by norm_num), ← pow_mul, Nat.mul_comm e 8]
  exact pow_le_pow_right₀ (by norm_num) h

private theorem dominate {k r : ℕ} (i : ℕ) (hrk : k ≤ 8*r) :
    (root ((i:ℝ)+1))^k ≤ ((i:ℝ)+1)^r := by
  have h1 : 1 ≤ root ((i:ℝ)+1) := by
    apply (pow_le_pow_iff_left₀ zero_le_one (root_nonneg _) (by decide : (8:ℕ) ≠ 0)).mp
    rw [one_pow, root_eight (by positivity)]
    simp
  refine (pow_le_pow_right₀ h1 hrk).trans_eq ?_
  rw [pow_mul, root_eight (by positivity)]

theorem advance {k p r e : ℕ} (prev : Stage k p)
    (price : outsideFive r ≤ (2:ℝ)^e) (m g : ℕ) (M : ℝ)
    (bounds : k+1 ≤ 8*r ∧ k+1 ≤ 64 ∧ 8*e ≤ m+p ∧ 40 ≤ m ∧ 2 ≤ g ∧ 2*g ≤ 70 ∧
      (2^(2*g-3))^2+2 ≤ 4*(2^m/2048+1))
    (cost : 0 < M ∧ M ≤ 5^8 ∧ (5:ℝ)^(k+1) ≤ M^8 ∧
      14*(((2*g:ℕ):ℝ)+1)*M^2 ≤ 2^(2*g)) :
    Stage (k+1) (m+p) := by
  obtain ⟨hr,hk,he,hm,hg,htop,hfit⟩ := bounds
  obtain ⟨hM,hmax,hpow,hd⟩ := cost
  let C := (root 2)^(m+p)
  have hC : 1 ≤ C := by simpa using (scale (e := 0) (p := m+p) (by omega))
  intro h z hz t i j hij
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases hcut : 2^m ≤ i
    · have hi : 2^40 ≤ i := (Nat.pow_le_pow_right (by decide) hm).trans hcut
      let n := 199*i/250
      by_cases ht : 2*n+2 ≤ t
      · let b := red z t j (fun _ => 0) 0
        by_cases hl : depth b < i/2048
        · exact shallow hz hk hi hij (by omega) (zero_le_one.trans hC) hl ih
        have hne : b ≠ 0 := red_nonzero (n := 0) (c := fun _ => 0) (k := 0)
          hz hij t (by simp) le_rfl
        have hc := red_centered z hij t (fun _ => 0) 0 0 le_rfl
        obtain ⟨hb,hs,_,_⟩ := depth_spec hne hc
        have hu := Window.depth_room hne hc
        let l := depth b
        let a := t-2*g-2*(l+1)
        have ha : a+2*g+2*(l+1)=t := by omega
        have hf : (2^(2*g-3))^2+2 ≤ 4*(l+1) := by omega
        have hh := deep (z := z) (l := l) a (reduced b) hi hij (by omega)
          hu hf hg htop hC hM hmax hpow hd (by rw [ha]; exact hb) hs
          (dominate (r := 8) i hk) (ih a (by omega))
        rwa [ha] at hh
      · have hshort := ((outside_bound r).2 i n rfl).2
        exact (mul_le_mul_of_nonneg_right (dominate i hr) (coeff_nonneg h z t i j)).trans
          ((hshort h z t j (by omega)).trans (price.trans (scale he)))
    · have hi : i < 2^m := by omega
      have hs : root ((i:ℝ)+1) ≤ (root 2)^m := by
        apply (pow_le_pow_iff_left₀ (root_nonneg _) (pow_nonneg (root_nonneg _) _)
          (by decide : (8:ℕ) ≠ 0)).mp
        rw [root_eight (by positivity), eighth_pow (by norm_num)]
        exact_mod_cast (show i+1 ≤ 2^m from hi)
      rw [pow_succ', mul_assoc, pow_add]
      exact mul_le_mul hs (prev h z hz t i j hij)
        (mul_nonneg (pow_nonneg (root_nonneg _) _) (coeff_nonneg h z t i j))
        (pow_nonneg (root_nonneg _) _)

end CollatzDeltaOne.Positive.Windows.Dyadic
end
