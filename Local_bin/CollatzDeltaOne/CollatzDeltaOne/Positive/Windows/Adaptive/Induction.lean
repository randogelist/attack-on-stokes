import CollatzDeltaOne.Positive.Windows.Adaptive.Deep

/-!
When less than half the remaining weight is used as the middle
length in pairs, the residual ratio is at most 2.02. For longer
middles the ratio can reach 4.9, but we have at least half the
weight available for the spacing estimate.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Adaptive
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

def Price (k g : ℕ) (R M : ℝ) : Prop :=
  0 < M ∧ M ≤ 5^8 ∧ R^k ≤ M^8 ∧ (25/8)*(((2*g:ℕ):ℝ)+1)*M^2 ≤ 2^(2*g)

def Plan (k m a g : ℕ) : Prop :=
  k ≤ 64 ∧ 27 ≤ m ∧ 2 ≤ a ∧ 2*a ≤ 70 ∧ 2 ≤ g ∧ 2*g ≤ 70 ∧
  (2^(2*a-3))^2+2 ≤ 4*(2^m/2048+1) ∧ (2^(2*g-3))^2+2 ≤ 2*2^m+4

theorem build {k p : ℕ} (m a g : ℕ) (A M : ℝ)
    (bounds : Plan k m a g)
    (cost : Price k a (101/50) A ∧ Price k g (49/10) M)
    (base : ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      i < 2^m → (root ((i:ℝ)+1))^k * coeff h z t i j ≤ (root 2)^p) :
    Stage k p := by
  obtain ⟨hk,hm,ha,ha',hg,hg',hfa,hfg⟩ := bounds
  let C := (root 2)^p
  have hC : 1 ≤ C := by simpa using (scale (e := 0) (p := p) (by omega))
  intro h z hz t i j hij
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases hcut : 2^m ≤ i
    · have hi : 2^27 ≤ i := (Nat.pow_le_pow_right (by decide) hm).trans hcut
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
        have step (d : ℕ) (R B : ℝ) (hd : 2 ≤ d) (hd' : 2*d ≤ 70)
            (hf : (2^(2*d-3))^2+2 ≤ 4*(l+1)) (hcost : Price k d R B)
            (hbound : ∀ q ≤ l+1+i/384+2*d, q ≤ i ∧
              (i:ℝ)+1 ≤ R * (((i-q:ℕ):ℝ)+1)) :
            (root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
          obtain ⟨hB,hmax,hpow,he⟩ := hcost
          let r := t-2*d-2*(l+1)
          have hr : r+2*d+2*(l+1)=t := by omega
          have hh := deep (z := z) (l := l) r (reduced b) hi hij (by omega)
            (by omega) hf hd hd' hC hB hmax hpow he hbound (by rw [hr]; exact hb) hs
            (dominate (r := 8) i hk) (ih r (by omega))
          rwa [hr] at hh
        by_cases half : 2*l < i
        · refine step a (101/50) A ha ha' (by omega) cost.1 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 50*((i:ℝ)+1) ≤ 101*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 50*(i+1) ≤ 101*(i-q+1) by omega)
          linarith only [he]
        · refine step g (49/10) M hg hg' (by omega) cost.2 ?_
          intro q hq
          refine ⟨by omega,?_⟩
          have he : 10*((i:ℝ)+1) ≤ 49*(((i-q:ℕ):ℝ)+1) := by
            exact_mod_cast (show 10*(i+1) ≤ 49*(i-q+1) by omega)
          linarith only [he]
      · exact (short (z := z) (j := j) hi (by omega : t ≤ 2*(199*i/250)+1)
          (dominate (r := 8) i hk)).trans hC
    · exact base h z hz t i j hij (lt_of_not_ge hcut)

theorem advance {k p : ℕ} (prev : Stage k p) (m a g : ℕ) (A M : ℝ)
    (bounds : Plan (k+1) m a g)
    (cost : Price (k+1) a (101/50) A ∧ Price (k+1) g (49/10) M) :
    Stage (k+1) (m+p) := by
  refine build m a g A M bounds cost ?_
  intro h z hz t i j hij hi
  have hs : root ((i:ℝ)+1) ≤ (root 2)^m := by
    apply (pow_le_pow_iff_left₀ (root_nonneg _) (pow_nonneg (root_nonneg _) _)
      (by decide : (8:ℕ) ≠ 0)).mp
    rw [root_eight (by positivity), eighth_pow (by norm_num)]
    exact_mod_cast (show i+1 ≤ 2^m from hi)
  rw [pow_succ', mul_assoc, pow_add]
  exact mul_le_mul hs (prev h z hz t i j hij)
    (mul_nonneg (pow_nonneg (root_nonneg _) _) (coeff_nonneg h z t i j))
    (pow_nonneg (root_nonneg _) _)

end CollatzDeltaOne.Positive.Windows.Adaptive
end
