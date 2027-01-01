import CollatzDeltaOne.Positive.Windows.Peak.Moments

/-!
Take one eighth of an order at a time. Compare nonnegative quantities
by raising to the eighth power. The tail estimate uses the next whole
order, while regular words pay only for the actual fractional order.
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

def root (x : ℝ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt x))

theorem root_nonneg (x : ℝ) : 0 ≤ root x := Real.sqrt_nonneg _

theorem root_eight {x : ℝ} (hx : 0 ≤ x) : (root x)^8 = x := by
  unfold root
  rw [show (8:ℕ) = 2*2*2 by decide, pow_mul, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

theorem eighth_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : ((root x)^k)^8 = x^k := by
  rw [← pow_mul, Nat.mul_comm k 8, pow_mul, root_eight hx]

private theorem residual {k i h j : ℕ} {z : Res h} {C M : ℝ}
    (hM : 0 < M) (hpow : (5:ℝ)^k ≤ M^8) (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → (root ((a:ℝ)+1))^k * coeff h z t a b ≤ C)
    (s : ℕ) (hs : Regular i s) :
    (root ((i:ℝ)+1))^k * coeff h z t (i-s) (j+s) ≤ M * C := by
  obtain ⟨hl,hu⟩ := hs
  have he : (i:ℝ)+1 ≤ 5 * (((i-s:ℕ):ℝ)+1) := by
    exact_mod_cast (show i+1 ≤ 5*(i-s+1) by omega)
  have hw : (root ((i:ℝ)+1))^k ≤ M * (root (((i-s:ℕ):ℝ)+1))^k := by
    apply (pow_le_pow_iff_left₀ (pow_nonneg (root_nonneg _) _)
      (mul_nonneg hM.le (pow_nonneg (root_nonneg _) _)) (by decide : (8:ℕ) ≠ 0)).mp
    rw [mul_pow, eighth_pow (by positivity), eighth_pow (by positivity)]
    refine (pow_le_pow_left₀ (by positivity) he k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  refine (mul_le_mul_of_nonneg_right hw (coeff_nonneg h z t (i-s) (j+s))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih (i-s) (by omega) (j+s) (by omega)) hM.le

private theorem inductive_step {i n k h j : ℕ} {z : Res h} {C B : ℝ} {M : ℝ} (hM : 0 < M) (hpow : (5:ℝ)^k ≤ M^8) (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h) (hC : 0 ≤ C) (hB : 100*B ≤ C)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → (root ((a:ℝ)+1))^k * coeff h z t a b ≤ C)
    (hc : (root ((i:ℝ)+1))^k * ((univ.filter fun w : Word (2*n) => ¬Regular i (wt w)).card:ℝ)
        ≤ B * (4:ℝ)^n)
    (hd : ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
      M * (∑ w ∈ S, prodDamp h z (t+2*n) j w) ≤ (99/100)*4^n) :
    (root ((i:ℝ)+1))^k * coeff h z (t+2*n) i j ≤ C := by
  let G := fun w : Word (2*n) => Regular i (wt w)
  let D := fun w : Word (2*n) => prodDamp h z (t+2*n) j w
  let F := fun w : Word (2*n) => D w * coeff h z t (i-wt w) (j+wt w)
  let A := (root ((i:ℝ)+1))^k
  have hA : 0 ≤ A := by unfold A root; positivity
  have hh : A * (∑ w ∈ univ.filter G, F w) ≤ C * ((99/100)*4^n) := by
    have hg : ∀ w ∈ univ.filter G, wt w ≤ i := by
      intro w hw
      have hw' : Regular i (wt w) := (mem_filter.mp hw).2
      obtain ⟨_,hu⟩ := hw'
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd _ hg) hC)
    change A * (∑ w ∈ univ.filter G, F w) ≤ C * (M * ∑ w ∈ univ.filter G, D w)
    simp only [mul_sum]
    refine sum_le_sum ?_
    intro w hw
    have hs := residual (z := z) hM hpow t hi hij ih (wt w) (mem_filter.mp hw).2
    calc
      _ = D w * (A * coeff h z t (i-wt w) (j+wt w)) := mul_left_comm _ _ _
      _ ≤ D w * (M*C) := mul_le_mul_of_nonneg_left hs (prodDamp_nonneg _ _ _ _ _)
      _ = _ := by ring
  have he : A * (∑ w ∈ univ.filter (fun w => ¬ G w), F w) ≤ B * 4^n := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hA) hc
    calc
      _ ≤ ∑ _w ∈ univ.filter (fun w => ¬ G w), (1:ℝ) :=
        sum_le_sum fun w _ => (mul_le_of_le_one_right
          (prodDamp_nonneg h z (t+2*n) j w) (coeff_le_one h z t (i-wt w) (j+wt w))).trans
            (prodDamp_le_one h z (t+2*n) j w)
      _ = _ := by simp [G]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^n)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (coeff_paths h z t i j n) hA).trans ?_
  change A * (∑ w, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not univ G F, mul_add]
  refine (add_le_add hh he).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hB (by positivity : (0:ℝ) ≤ 4^n)]

/-- Use a separate bound below the cutoff. This lets a lower moment
pay for most of the new moment in the base case. -/
theorem coeff_from (k r R : ℕ) (C M : ℝ) (hrk : k ≤ 8*r)
    (hM : 0 < M) (hpow : (5:ℝ)^k ≤ M^8) (hR : 1 ≤ R)
    (hb : 100 * outsideFive r ≤ C)
    (base : ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
        i < R → (root ((i:ℝ)+1))^k * coeff h z t i j ≤ C)
    (hd :
    ∀ i n h : ℕ, R ≤ i → n = 199*i/250 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        M * (∑ w ∈ S, prodDamp h z t j w) ≤ (99/100)*4^n) :
    ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      (root ((i:ℝ)+1))^k * coeff h z t i j ≤ C := by
  obtain ⟨hB,hc⟩ := outside_bound r
  generalize outsideFive r = B at hB hc hb
  have hC : 0 ≤ C := (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) hB).trans hb
  intro h z hz t i j hij
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    by_cases hr : R ≤ i
    · let n := 199*i/250
      obtain ⟨hout,hshort⟩ := hc i n rfl
      have hdom : (root ((i:ℝ)+1))^k ≤ ((i:ℝ)+1)^r := by
        have h1 : 1 ≤ root ((i:ℝ)+1) := by
          apply (pow_le_pow_iff_left₀ zero_le_one (root_nonneg _) (by decide : (8:ℕ) ≠ 0)).mp
          rw [one_pow, root_eight (by positivity)]
          simp
        refine (pow_le_pow_right₀ h1 hrk).trans_eq ?_
        rw [pow_mul, root_eight (by positivity)]
      by_cases ht : 2*n+2 ≤ t
      · let a := t-2*n
        have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
        have hstep := inductive_step (z := z) (n := n) (k := k) hM hpow a (hR.trans hr) hij hC hb
          (fun q hq b h' => ih q hq a b h') ((mul_le_mul_of_nonneg_right hdom (by positivity)).trans hout)
          (hd i n h hr rfl z hz (a+2*n) j hij (by omega))
        rwa [ha] at hstep
      · exact (mul_le_mul_of_nonneg_right hdom (coeff_nonneg h z t i j)).trans
          ((hshort h z t j (by omega)).trans (by linarith only [hb,hB]))
    · exact base h z hz t i j hij (lt_of_not_ge hr)

end CollatzDeltaOne.Positive.Windows.Eighth
end
