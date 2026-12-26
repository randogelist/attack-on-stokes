import EmporerAllDimensions.Spine.SchwartzSampling
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
A redundant real expansion suffices for the scalar problem. Synthesis of
an arbitrary rapid sequence is proved directly by termwise differentiation.
In particular, no completeness instance for the Schwartz topology is needed.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.SchwartzSeries

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open SchwartzSplit RealSlots Filter
open scoped SchwartzMap BigOperators Topology ContDiff

variable {d : ℕ}

def Polynomial (u : ℕ → Scalar d) : Prop :=
  ∀ k j : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, SchwartzMap.seminorm ℝ k j (u n) ≤ C * rapidWeight m n

def Rapid (a : ℕ → Scalar d →ₗ[ℝ] ℝ) : Prop :=
  ∀ m : ℕ, ∃ p : Seminorm ℝ (Scalar d), Continuous p ∧
    ∀ f n, rapidWeight m n * ‖a n f‖ ≤ p f

section Synthesis
variable (u : ℕ → Scalar d) (hu : Polynomial u)

private def term (c : rapidSpace) (n : ℕ) : Scalar d := c.val n • u n

private def major (c : rapidSpace) (k j n : ℕ) : ℝ :=
  SchwartzMap.seminorm ℝ k j (term u c n)

include hu in
private theorem major_bound (k j : ℕ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ c : rapidSpace, Summable (major u c k j) ∧
      (∑' n, major u c k j n) ≤ C * rapidMass m c.val := by
  obtain ⟨m,C,hC,h⟩ := hu k j
  refine ⟨m,C,hC,fun c => ?_⟩
  have hle (n : ℕ) : major u c k j n ≤ C * (rapidWeight m n * ‖c.val n‖) := by
    unfold major term
    rw [map_smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)).trans_eq (by ring)
  have hg := (show Summable (fun n => rapidWeight m n * ‖c.val n‖) from c.property m).mul_left C
  have hf := Summable.of_nonneg_of_le (fun n => apply_nonneg _ _) hle hg
  exact ⟨hf, (hf.tsum_le_tsum hle hg).trans_eq tsum_mul_left⟩

include hu in
private theorem major_summable (c : rapidSpace) (k j : ℕ) : Summable (major u c k j) := by
  obtain ⟨_,_,_,h⟩ := major_bound u hu k j
  exact (h c).1

include hu in
theorem value_summable (c : rapidSpace) (x : V d) :
    Summable (fun n => c.val n * u n x) :=
  .of_norm_bounded (major_summable u hu c 0 0)
    (fun n => SchwartzMap.norm_le_seminorm ℝ (term u c n) x)

def series (c : rapidSpace) (x : V d) : ℝ := ∑' n, c.val n * u n x

include hu in
theorem smooth_series (c : rapidSpace) : ContDiff ℝ ∞ (series u c) := by
  exact contDiff_tsum (𝕜 := ℝ) (N := ⊤)
    (f := fun n => ⇑(term u c n)) (v := major u c 0)
    (fun n => (term u c n).smooth ⊤) (fun j _ => major_summable u hu c 0 j)
    (fun j n x _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (term u c n) j x)

include hu in
theorem bound_series (c : rapidSpace) (k j : ℕ) (x : V d) :
    ‖x‖^k * ‖iteratedFDeriv ℝ j (series u c) x‖ ≤ ∑' n, major u c k j n := by
  have hder := iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := ⊤)
    (f := fun n => ⇑(term u c n)) (v := major u c 0)
    (fun n => (term u c n).smooth ⊤) (fun l _ => major_summable u hu c 0 l)
    (fun l n y _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (term u c n) l y)
    (k := j) le_top x
  let g := fun n => iteratedFDeriv ℝ j (term u c n) x
  have hn : Summable (fun n => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (term u c n) j x)
      (major_summable u hu c 0 j)
  change ‖x‖^k * ‖iteratedFDeriv ℝ j (fun y => ∑' n, term u c n y) x‖ ≤ _
  rw [hder]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn)
    (pow_nonneg (norm_nonneg x) k)).trans ?_
  rw [← tsum_mul_left]
  exact (hn.mul_left _).tsum_le_tsum
    (fun n => SchwartzMap.le_seminorm ℝ k j (term u c n) x) (major_summable u hu c k j)

def synthLinear (hu : Polynomial u) : rapidSpace →ₗ[ℝ] Scalar d where
  toFun c := ⟨series u c, smooth_series u hu c, fun k j => ⟨_,bound_series u hu c k j⟩⟩
  map_add' c b := by
    apply DFunLike.ext
    intro x
    change (∑' n, (c.val n + b.val n) * u n x) = series u c x + series u b x
    simp only [add_mul]
    exact (value_summable u hu c x).tsum_add (value_summable u hu b x)
  map_smul' t c := by
    apply DFunLike.ext
    intro x
    change (∑' n, (t * c.val n) * u n x) = t * ∑' n, c.val n * u n x
    simp only [mul_assoc, tsum_mul_left]

def synth (hu : Polynomial u) :
    letI : TopologicalSpace rapidSpace := rapidTopology
    rapidSpace →L[ℝ] Scalar d := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  refine { synthLinear u hu with cont := ?_ }
  apply continuous_iff_continuousAt.mpr
  intro c
  apply ((schwartz_withSeminorms ℝ (V d) ℝ).tendsto_nhds
    (synthLinear u hu) (synthLinear u hu c)).mpr
  rintro ⟨k,j⟩ ε hε
  obtain ⟨m,C,hC,h⟩ := major_bound u hu k j
  have ht := ((tendsto_rapid (𝓝 c) id c).mp tendsto_id m).const_mul C
  simp only [mul_zero,id_eq] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with b hb
  change SchwartzMap.seminorm ℝ k j (synthLinear u hu b - synthLinear u hu c) < ε
  rw [← map_sub]
  have hle := SchwartzMap.seminorm_le_bound ℝ k j (synthLinear u hu (b-c))
    (show 0 ≤ ∑' n, major u (b-c) k j n from tsum_nonneg fun _ => apply_nonneg _ _)
    (bound_series u hu (b-c) k j)
  exact lt_of_le_of_lt (hle.trans (h (b-c)).2) hb

end Synthesis

section Analysis

variable (a : ℕ → Scalar d →ₗ[ℝ] ℝ) (ha : Rapid a)

private def decay (n : ℕ) := 1 / (1 + (n : ℝ)) ^ 2

private theorem decay_sum : Summable decay := by
  change Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2)
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h' := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr h
  exact h'.congr (fun n => by simp [add_comm])

include ha in
theorem coefficient_bound (m : ℕ) :
    ∃ p : Seminorm ℝ (Scalar d), Continuous p ∧ ∀ f,
      Summable (fun n => rapidWeight m n * ‖a n f‖) ∧
      rapidMass m (fun n => a n f) ≤ (∑' n, decay n) * p f := by
  obtain ⟨p,hp,h⟩ := ha (m+2)
  refine ⟨p,hp,fun f => ?_⟩
  have he (n : ℕ) : rapidWeight m n * ‖a n f‖ ≤ decay n * p f := by
    have hh := h f n
    unfold rapidWeight at hh
    rw [pow_add] at hh
    unfold rapidWeight decay
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_right_comm]
    exact hh
  have hg := decay_sum.mul_right (p f)
  have hf := Summable.of_nonneg_of_le (fun n => by unfold rapidWeight; positivity) he hg
  exact ⟨hf, (hf.tsum_le_tsum he hg).trans_eq tsum_mul_right⟩

def analysisLinear (ha : Rapid a) : Scalar d →ₗ[ℝ] rapidSpace where
  toFun f := ⟨fun n => a n f, fun m => by
    obtain ⟨_,_,h⟩ := coefficient_bound a ha m
    exact (h f).1⟩
  map_add' f g := Subtype.ext (funext fun n => map_add (a n) f g)
  map_smul' t f := Subtype.ext (funext fun n => map_smul (a n) t f)

def analyze (ha : Rapid a) :
    letI : TopologicalSpace rapidSpace := rapidTopology
    Scalar d →L[ℝ] rapidSpace := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  refine { analysisLinear a ha with cont := ?_ }
  apply continuous_iff_continuousAt.mpr
  intro f
  apply (tendsto_rapid (𝓝 f) (analysisLinear a ha) (analysisLinear a ha f)).mpr
  intro m
  obtain ⟨p,hp,h⟩ := coefficient_bound a ha m
  have hs : Continuous (fun g : Scalar d => g - f) := continuous_id.sub continuous_const
  have ht : Tendsto (fun g : Scalar d => p (g-f)) (𝓝 f) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using (hp.comp hs).tendsto f
  have hmul := ht.const_mul (∑' n, decay n)
  rw [mul_zero] at hmul
  refine squeeze_zero (fun g => (norm_nonneg _).trans_eq (norm_rapidLevel _ _)) ?_ hmul
  intro g
  rw [← map_sub]
  exact (h (g-f)).2

end Analysis

/-- A pointwise expansion with rapid functionals and polynomially growing
atoms. The functionals may be redundant and need not recover arbitrary
sequences when applied to a synthesized function. -/
structure Expansion (d : ℕ) where
  atoms : ℕ → Scalar d
  coeff : ℕ → Scalar d →ₗ[ℝ] ℝ
  polynomial : Polynomial atoms
  rapid : Rapid coeff
  recover : ∀ (f : Scalar d) (x : V d), HasSum (fun n => coeff n f * atoms n x) (f x)

theorem left_inverse (e : Expansion d) (f : Scalar d) :
    synth e.atoms e.polynomial (analyze e.coeff e.rapid f) = f := by
  apply DFunLike.ext
  intro x
  exact (e.recover f x).tsum_eq

end EmporerAllDimensions.SchwartzSeries
end
