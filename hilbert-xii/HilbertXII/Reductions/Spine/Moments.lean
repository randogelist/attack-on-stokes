import HilbertXII.Dirichlet.Spine.Prime

/-! BX111. The Mellin moment differences and their polynomial tests.
The remaining approximation problem is scalar and involves no prime index.
The finite-cut proof uses the trivial weight as a positive majorant, so
the tested weight may be complex. -/

noncomputable section
namespace HilbertXII.Reductions
open HilbertXII.Dirichlet Filter
open scoped Topology Classical

def Expansion (A : PrimeIndex) (w : ℕ → ℂ) (m : ℂ) : Prop :=
  ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧ ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
    A.primeSum w s = R s - m * Complex.log (s - 1)

namespace Mellin

def scale (k : ℕ) : ℝ := k + 1
def step (X : ℕ) : ℝ := (Real.log X)⁻¹
def point (k X : ℕ) : ℂ := 1 + Complex.ofReal (scale k) * Complex.ofReal (step X)
def moment (k : ℕ) : ℂ :=
  Complex.log (Complex.ofReal (scale (k+1))) - Complex.log (Complex.ofReal (scale k))

theorem point_limit (k : ℕ) : Tendsto (point k) atTop (𝓝 1) := by
  have ht : Tendsto step atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hc := (Complex.continuous_ofReal.tendsto 0).comp ht
  have hl := (hc.const_mul (Complex.ofReal (scale k))).const_add (1 : ℂ)
  rw [Complex.ofReal_zero, mul_zero, add_zero] at hl
  exact hl

theorem point_right (k : ℕ) : ∀ᶠ X in atTop, 1 < (point k X).re := by
  filter_upwards [eventually_gt_atTop 1] with X hX
  have hp := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hX)
  rw [point, ← Complex.ofReal_mul, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  unfold step scale
  exact lt_add_of_pos_right _ (by positivity)

private theorem log_point (k X : ℕ) (h : 1 < (point k X).re) :
    Complex.log (point k X - 1) =
      Complex.log (Complex.ofReal (scale k)) + Complex.log (Complex.ofReal (step X)) := by
  have hn : Complex.ofReal (step X) ≠ 0 := by
    intro he
    rw [point, he, mul_zero, add_zero, Complex.one_re] at h
    exact (lt_irrefl _ h)
  have hs : 0 < scale k := by unfold scale; positivity
  rw [point, add_sub_cancel_left, Complex.log_ofReal_mul hs hn, Complex.ofReal_log hs.le]

variable {A : PrimeIndex} {w : ℕ → ℂ} {m : ℂ}

def difference (A : PrimeIndex) (w : ℕ → ℂ) (k X : ℕ) : ℂ :=
  A.primeSum w (point k X) - A.primeSum w (point (k+1) X)

/-- (183). The unknown regular constant disappears for every k. -/
theorem moment_limit (h : Expansion A w m) (k : ℕ) :
    Tendsto (difference A w k) atTop (𝓝 (m * moment k)) := by
  obtain ⟨R, hr, he⟩ := h
  have ht (i : ℕ) := hr.continuousAt.tendsto.comp (point_limit i)
  have hm : Tendsto (fun _ : ℕ => m * moment k) atTop (𝓝 (m * moment k)) :=
    tendsto_const_nhds
  have hl := ((ht k).sub (ht (k+1))).add hm
  rw [sub_self, zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [(point_limit k).eventually he, (point_limit (k+1)).eventually he,
    point_right k, point_right (k+1)] with X h₁ h₂ h₃ h₄
  simp only [Function.comp_apply, difference, h₁ h₃, h₂ h₄,
    log_point k X h₃, log_point (k+1) X h₄, moment]
  ring

variable {n : ℕ}

def atom (k X q : ℕ) : ℂ :=
  1 / (q : ℂ) ^ point k X - 1 / (q : ℂ) ^ point (k+1) X

def cut (X q : ℕ) : ℂ :=
  if q ≤ X ∧ ¬ q ≤ Nat.sqrt X then 1 / (q : ℂ) else 0

def test (c : Fin n → ℂ) (X q : ℕ) : ℂ := ∑ i, c i * atom i.val X q
def mass (c : Fin n → ℂ) : ℂ := ∑ i, c i * moment i.val

def total (A : PrimeIndex) (w : ℕ → ℂ) (c : Fin n → ℂ) (X : ℕ) : ℂ :=
  ∑ i, c i * difference A w i.val X

theorem total_limit (h : Expansion A w m) (c : Fin n → ℂ) :
    Tendsto (total A w c) atTop (𝓝 (m * mass c)) := by
  unfold total mass
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  rw [mul_left_comm m (c i)]
  exact (moment_limit h i.val).const_mul (c i)

theorem finite_hasSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (h : ∀ i, HasSum (f i) (g i)) :
    HasSum (fun p => ∑ i ∈ s, f i p) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasSum_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def Absolute (A : PrimeIndex) (w : ℕ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → Summable (A.term w s)

theorem total_hasSum (h : Absolute A w) (c : Fin n → ℂ) :
    ∀ᶠ X in atTop, HasSum (fun p => w p * test c X (A.Q p)) (total A w c X) := by
  have he : ∀ᶠ X in atTop, ∀ i : Fin n,
      1 < (point i.val X).re ∧ 1 < (point (i.val+1) X).re :=
    eventually_all.mpr fun i => (point_right i.val).and (point_right (i.val+1))
  filter_upwards [he] with X hX
  unfold total test
  simp only [Finset.mul_sum]
  apply finite_hasSum Finset.univ
    (fun (i : Fin n) p => w p * (c i * atom i.val X (A.Q p)))
    (fun i => c i * difference A w i.val X)
  intro i
  have ht := ((h _ (hX i).1).hasSum.sub (h _ (hX i).2).hasSum).mul_left (c i)
  have eqTerms : (fun p => w p * (c i * atom i.val X (A.Q p))) =
      (fun p => c i * (A.term w (point i.val X) p - A.term w (point (i.val+1) X) p)) := by
    funext p
    simp only [atom, PrimeIndex.term, div_eq_mul_inv, one_mul]
    ring
  change HasSum (fun p => w p * (c i * atom i.val X (A.Q p))) (c i * difference A w i.val X)
  rw [eqTerms]
  exact ht

private theorem cut_sum (A : PrimeIndex) (w : ℕ → ℂ) (X : ℕ) :
    HasSum (fun p => w p * cut X (A.Q p)) (A.moving w X) := by
  let S := A.places X \ A.places (Nat.sqrt X)
  change Tendsto (fun t : Finset ℕ => ∑ p ∈ t, w p * cut X (A.Q p)) atTop (𝓝 (A.moving w X))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop S] with t ht
  calc
    _ = ∑ p ∈ S, w p * cut X (A.Q p) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hh : A.Q p ≤ X ∧ ¬ A.Q p ≤ Nat.sqrt X := by
        simpa only [S, Finset.mem_sdiff, A.spec] using hp
      rw [cut, if_pos hh, ← mul_div_assoc, mul_one]
    _ = _ := by
      apply Finset.sum_subset ht
      intro p _ hp
      have hh : ¬ (A.Q p ≤ X ∧ ¬ A.Q p ≤ Nat.sqrt X) := by
        simpa only [S, Finset.mem_sdiff, A.spec] using hp
      rw [cut, if_neg hh, mul_zero]

/-- For z = q^(-1/log X), atom k is z(1-z) z^k / q. These are two
polynomial tests, an approximant and a nonnegative error envelope.
The bounds are pointwise scalar inequalities plus finite moment bounds.
There is no quantification over prime data or Dirichlet series. -/
def WindowApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ c d : Fin n → ℂ,
    ‖mass c - logTwo‖ < ε ∧ ‖mass d‖ < ε ∧
    ∀ᶠ X in atTop, ∀ q : ℕ, 0 < q → ‖cut X q - test c X q‖ ≤ (test d X q).re

private theorem error_bound (hw : Absolute A w) (h₁ : Absolute A (fun _ => 1))
    {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B) (c d : Fin n → ℂ)
    (he : ∀ᶠ X in atTop, ∀ q : ℕ, 0 < q → ‖cut X q - test c X q‖ ≤ (test d X q).re) :
    ∀ᶠ X in atTop, ‖A.moving w X - total A w c X‖ ≤ B * ‖total A (fun _ => 1) d X‖ := by
  filter_upwards [total_hasSum hw c, total_hasSum h₁ d, he] with X hc hd hx
  have ha := (cut_sum A w X).sub hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
    ((norm_nonneg _).trans (hb 0)))
  change Tendsto (fun t : Finset ℕ => ∑ p ∈ t,
    (w p * cut X (A.Q p) - w p * test c X (A.Q p))) atTop (𝓝 (A.moving w X - total A w c X)) at ha
  change Tendsto (fun t : Finset ℕ => ∑ p ∈ t, (1 : ℂ) * test d X (A.Q p)) atTop
    (𝓝 (total A (fun _ => 1) d X)) at hd
  have ht := (Complex.continuous_re.tendsto _).comp hd
  refine le_of_tendsto_of_tendsto ha.norm (ht.const_mul B) ?_
  refine Eventually.of_forall fun s => ?_
  change ‖∑ p ∈ s, (w p * cut X (A.Q p) - w p * test c X (A.Q p))‖ ≤
    B * (∑ p ∈ s, (1 : ℂ) * test d X (A.Q p)).re
  simp only [one_mul, Complex.re_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hb p) (hx _ (A.pos p)) (norm_nonneg _)
    ((norm_nonneg _).trans (hb 0))

theorem moving_of_expansion (hpoly : WindowApproximation)
    (hw : Absolute A w) (h₁ : Absolute A (fun _ => 1))
    (h : Expansion A w m) (htriv : Expansion A (fun _ => 1) 1)
    {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B) :
    Tendsto (A.moving w) atTop (𝓝 (m * logTwo)) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (B + ‖m‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n, c, d, hc, hd, he⟩ := hpoly δ hδ
  have hsmall : B * ‖1 * mass d‖ + ‖m * mass c - m * logTwo‖ < ε := by
    rw [one_mul, ← mul_sub, norm_mul]
    have hδ' : (B + ‖m‖ + 1) * δ = ε := by
      unfold δ
      have hden : B + ‖m‖ + 1 ≠ 0 := by positivity
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hd.le hB, mul_le_mul_of_nonneg_left hc.le (norm_nonneg m)]
  have hl := (((total_limit htriv d).norm).const_mul B).add
    (((total_limit h c).sub_const (m * logTwo)).norm)
  filter_upwards [error_bound hw h₁ hb c d he, hl.eventually (gt_mem_nhds hsmall)] with X hx ht
  refine (dist_triangle _ (total A w c X) _).trans_lt ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact lt_of_le_of_lt (add_le_add hx le_rfl) ht

end Mellin
end HilbertXII.Reductions
end
