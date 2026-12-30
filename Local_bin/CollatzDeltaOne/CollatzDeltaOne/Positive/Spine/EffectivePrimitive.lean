import CollatzDeltaOne.Positive.Spine.EffectiveScale
import CollatzUniformPrefixBound.Spine.Primitive

/-! Explicit constants for primitive characters. The two geometric estimates
control the number of damping events and the atypical binomial tail. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Effective
open Finset CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def dampingTarget (k : ℕ) : ℝ := 1 / (4 * (20:ℝ)^k)

-- FixedQuota's 30-step split keeps the damping depth integral.
private def scanTheta : ℝ := (1+pairRho)/2

private theorem scanTheta_le : scanTheta ≤ 99/100 := by
  have ht : (1:ℝ)/10 ≤ Real.sin (π/28) := by
    refine le_trans ?_ (Real.sin_ge_sub_cube (show 0 ≤ π/28 by positivity))
    have hc : (π/28)^3 ≤ (1/7:ℝ)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
    linarith [Real.pi_gt_three]
  unfold scanTheta pairRho
  rw [show π/14 = 2*(π/28) by ring, Real.cos_two_mul_eq_one_sub]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10) ht 2]

private theorem quota_decay (N : ℕ) :
    scanTheta^(300*N+140) ≤ 1 / (4 * (20:ℝ)^N) := by
  have hp : 0 ≤ scanTheta := by unfold scanTheta; linarith only [pairRho_nonneg]
  have h30 : scanTheta^30 ≤ (37:ℝ)/50 :=
    (pow_le_pow_left₀ hp scanTheta_le 30).trans (by norm_num)
  have hu : scanTheta^300 ≤ (1:ℝ)/20 := by
    calc
      scanTheta^300 = (scanTheta^30)^10 := pow_mul scanTheta 30 10
      _ ≤ ((37:ℝ)/50)^10 := pow_le_pow_left₀ (pow_nonneg hp 30) h30 10
      _ ≤ (1:ℝ)/20 := by norm_num
  have hv : scanTheta^140 ≤ (1:ℝ)/4 :=
    (pow_le_pow_left₀ hp scanTheta_le 140).trans (by norm_num)
  rw [pow_add, pow_mul]
  calc
    _ ≤ ((1:ℝ)/20)^N * (1/4) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hu _) hv (by positivity) (by positivity)
    _ = _ := by rw [div_pow, one_pow, div_mul_div_comm, one_mul, mul_comm ((20:ℝ)^N)]

def dampingDepth (k : ℕ) : ℕ := 300*k+140

def dampingStart (k : ℕ) : ℕ :=
  cutoff (2*dampingDepth k+1) (dampingTarget k) + 1

def outsideCost (k : ℕ) : ℝ := 20 * geom k (999/1000)

/-- Cost of the initial range and the atypical paths in the induction. -/
def coeffCost (k : ℕ) : ℝ :=
  ((dampingStart k : ℝ)+1)^k + 2 * outsideCost k

private theorem damping_from (k M R : ℕ)
    (he : ((1+pairRho)/2)^M ≤ dampingTarget k)
    (hc : ∀ i : ℕ, R ≤ i →
      1000 ≤ i ∧ 100*(Nat.log 2 i+1) ≤ i ∧ 1 ≤ i/(100*(2*M+1+1)) ∧
        cost (2*M+1) i ≤ dampingTarget k) :
    ∀ i n h : ℕ, R ≤ i → n = 9*i/10 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (20:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n / 2 := by
  let δ := dampingTarget k
  intro i n h hri hn z hz t j hij ht S hw
  obtain ⟨hi,hg,hL,hcost⟩ := hc i hri
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < M
  let F := fun w : Word (2*n) => prodDamp h z t j w
  have hf : (∑ w ∈ S.filter p, F w) ≤ δ * 4^n := by
    calc
      _ ≤ ∑ _w ∈ S.filter p, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((S.filter p).card:ℝ) := by simp
      _ ≤ cost (2*M+1) i * 4^n :=
        few_norms (M := M) hi hg hL hn hz hij ht _ (fun w h' => hw w (mem_filter.mp h').1)
          (fun _ h' => (mem_filter.mp h').2)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost (by positivity)
  have hm : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * δ :=
    (sum_prodDamp_many h z t j n M pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left he (by positivity))
  change (20:ℝ)^k * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf hm) (by positivity :
    (0:ℝ) ≤ 20^k)).trans_eq ?_
  unfold δ dampingTarget
  field_simp
  <;> ring

private theorem outside_bound (k : ℕ) :
    0 ≤ outsideCost k ∧ ∀ i n : ℕ, n=9*i/10 →
      (((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Typical i (wt w)).card:ℝ)
        ≤ outsideCost k * (4:ℝ)^n) ∧
      (∀ h : ℕ, ∀ z : Res h, ∀ t j : ℕ, t < 2*n+2 →
        ((i:ℝ)+1)^k * coeff h z t i j ≤ outsideCost k) := by
  obtain ⟨hA,hcost⟩ := geom_bound k (by norm_num : (0:ℝ) < 999/1000) (by norm_num)
  unfold outsideCost
  generalize geom k (999/1000) = A at hA hcost ⊢
  refine ⟨by positivity, ?_⟩
  intro i n hn
  constructor
  · calc
      _ ≤ ((i:ℝ)+1)^k * (20 * (999/1000:ℝ)^i * 4^n) :=
        mul_le_mul_of_nonneg_left (atypical_card hn) (by positivity)
      _ = 20 * (((i:ℝ)+1)^k * (999/1000:ℝ)^i) * 4^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcost i) (by norm_num)) (by positivity)
  · intro h z t j ht
    calc
      _ ≤ ((i:ℝ)+1)^k * (10 * (999/1000:ℝ)^i) :=
        mul_le_mul_of_nonneg_left (short_coeff hn h z t j ht) (by positivity)
      _ = 10 * (((i:ℝ)+1)^k * (999/1000:ℝ)^i) := by ring
      _ ≤ 10*A := mul_le_mul_of_nonneg_left (hcost i) (by norm_num)
      _ ≤ 20*A := mul_le_mul_of_nonneg_right (by norm_num) hA

private theorem residual {k i h j : ℕ} {z : Res h} {C : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (s : ℕ) (hs : Typical i s) :
    ((i:ℝ)+1)^k * coeff h z t (i-s) (j+s) ≤ (20:ℝ)^k * C := by
  obtain ⟨hl,hu⟩ := hs
  have he : (i:ℝ)+1 ≤ 20 * (((i-s:ℕ):ℝ)+1) := by
    exact_mod_cast (show i+1 ≤ 20*(i-s+1) by omega)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he k)
    (coeff_nonneg h z t (i-s) (j+s))).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ih (i-s) (by omega) (j+s) (by omega)) (by positivity)

private theorem inductive_step {i n k h j : ℕ} {z : Res h} {C B : ℝ} (t : ℕ)
    (hi : 1 ≤ i) (hij : i+j=h) (hC : 0 ≤ C) (hB : 2*B ≤ C)
    (ih : ∀ a < i, ∀ b : ℕ, a+b=h → ((a:ℝ)+1)^k * coeff h z t a b ≤ C)
    (hc : ((i:ℝ)+1)^k * ((univ.filter fun w : Word (2*n) => ¬Typical i (wt w)).card:ℝ)
        ≤ B * (4:ℝ)^n)
    (hd : ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
      (20:ℝ)^k * (∑ w ∈ S, prodDamp h z (t+2*n) j w) ≤ 4^n / 2) :
    ((i:ℝ)+1)^k * coeff h z (t+2*n) i j ≤ C := by
  let G := fun w : Word (2*n) => Typical i (wt w)
  let D := fun w : Word (2*n) => prodDamp h z (t+2*n) j w
  let F := fun w : Word (2*n) => D w * coeff h z t (i-wt w) (j+wt w)
  let A := ((i:ℝ)+1)^k
  have hA : 0 ≤ A := by unfold A; positivity
  have hh : A * (∑ w ∈ univ.filter G, F w) ≤ C * (4^n / 2) := by
    have hg : ∀ w ∈ univ.filter G, wt w ≤ i := by
      intro w hw
      have hw' : Typical i (wt w) := (mem_filter.mp hw).2
      obtain ⟨_,hu⟩ := hw'
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd _ hg) hC)
    change A * (∑ w ∈ univ.filter G, F w) ≤ C * (20^k * ∑ w ∈ univ.filter G, D w)
    simp only [mul_sum]
    refine sum_le_sum ?_
    intro w hw
    have hs := residual (z := z) t hi hij ih (wt w) (mem_filter.mp hw).2
    calc
      _ = D w * (A * coeff h z t (i-wt w) (j+wt w)) := mul_left_comm _ _ _
      _ ≤ D w * (20^k*C) := mul_le_mul_of_nonneg_left hs (prodDamp_nonneg _ _ _ _ _)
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

/-- Use any proved attenuation estimate at the indicated starting depth. -/
theorem coeff_of_attenuation (k R : ℕ) (hR : 1 ≤ R)
    (hd :
    ∀ i n h : ℕ, R ≤ i → n = 9*i/10 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (20:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n / 2) : 0 ≤ (((R:ℝ)+1)^k + 2 * outsideCost k) ∧
    ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^k * coeff h z t i j ≤ (((R:ℝ)+1)^k + 2 * outsideCost k) := by
  obtain ⟨hB,hc⟩ := outside_bound k
  generalize outsideCost k = B at hB hc ⊢
  let C := ((R:ℝ)+1)^k + 2*B
  have hC : 0 ≤ C := by unfold C; positivity
  have hb : 2*B ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨hC,?_⟩
  intro h z hz t i j hij
  change ((i:ℝ)+1)^k * coeff h z t i j ≤ C
  induction i using Nat.strongRecOn generalizing t j with
  | ind i ih =>
    by_cases hr : R ≤ i
    · let n := 9*i/10
      obtain ⟨hout,hshort⟩ := hc i n rfl
      by_cases ht : 2*n+2 ≤ t
      · let a := t-2*n
        have ha : a+2*n=t := Nat.sub_add_cancel (by omega)
        have hstep := inductive_step (z := z) (n := n) (k := k) a (hR.trans hr) hij hC hb
          (fun q hq b h' => ih q hq a b h') hout
          (hd i n h hr rfl z hz (a+2*n) j hij (by omega))
        rwa [ha] at hstep
      · exact (hshort h z t j (by omega)).trans (by linarith only [hb,hB])
    · have hsmall : (i:ℝ)+1 ≤ (R:ℝ)+1 :=
        add_le_add (Nat.cast_le.mpr (by omega : i ≤ R)) le_rfl
      exact (mul_le_of_le_one_right (by positivity) (coeff_le_one h z t i j)).trans
        ((pow_le_pow_left₀ (by positivity) hsmall k).trans (le_add_of_nonneg_right (by positivity)))

/-- Uniform in the modulus, primitive character, length and exposed weight. -/
theorem coeff_bound_from (k M R : ℕ) (hR : 1 ≤ R)
    (he : ((1+pairRho)/2)^M ≤ dampingTarget k)
    (hc : ∀ i : ℕ, R ≤ i →
      1000 ≤ i ∧ 100*(Nat.log 2 i+1) ≤ i ∧ 1 ≤ i/(100*(2*M+1+1)) ∧
        cost (2*M+1) i ≤ dampingTarget k) : 0 ≤ (((R:ℝ)+1)^k + 2 * outsideCost k) ∧
    ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^k * coeff h z t i j ≤ (((R:ℝ)+1)^k + 2 * outsideCost k) := by
  have hd := damping_from k M R he hc
  exact coeff_of_attenuation k R hR hd

theorem coeff_bound (k : ℕ) : 0 ≤ coeffCost k ∧
    ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^k * coeff h z t i j ≤ coeffCost k := by
  refine coeff_bound_from k (dampingDepth k) (dampingStart k) (Nat.succ_pos _)
    (quota_decay k) ?_
  intro i hi
  exact cutoff_bound (2*dampingDepth k+1) (δ := dampingTarget k)
    (by unfold dampingTarget; positivity) i (Nat.le_of_lt hi)

end CollatzDeltaOne.Positive.Effective
end
