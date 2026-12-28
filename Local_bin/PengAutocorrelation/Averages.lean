import Certificate
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
Use q = -log t as the integration variable. The half-open intervals are
chosen so a forward step is strictly larger than the width of the window.
-/
noncomputable section
namespace Peng.Cert
open Real MeasureTheory

def Avg (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Integrable f ∧ (∫ t, f t) = c * ell

namespace Avg
variable {f g : ℝ → ℝ} {a b : ℝ}

lemma add (hf : Avg f a) (hg : Avg g b) : Avg (fun t => f t + g t) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_mul]⟩

lemma mul (hf : Avg f a) (c : ℝ) : Avg (fun t => f t * c) (a*c) :=
  ⟨hf.1.mul_const c, by rw [integral_mul_const,hf.2]; ring⟩

lemma smul (c : ℝ) (hf : Avg f a) : Avg (fun t => c * f t) (c*a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul,hf.2]; ring⟩

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Avg (F i) (A i)) :
    Avg (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  have hi := fun i h' => (h i h').1
  refine ⟨integrable_finsetSum s hi, ?_⟩
  rw [integral_finsetSum s hi, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i h' => (h i h').2

lemma mono (hf : Avg f a) (hg : Avg g b) (h : ∀ t, f t ≤ g t) : a ≤ b := by
  have hu := integral_mono hf.1 hg.1 h
  rw [hf.2,hg.2] at hu
  exact le_of_mul_le_mul_right hu ell_pos

lemma congr (hf : Avg f a) (he : ∀ t, f t = g t) (ha : a = b) : Avg g b :=
  (funext he : f = g) ▸ ha ▸ hf

end Avg

def band (c : ℝ) := Set.Ioc (c + -(ell/2)) (c + ell/2)
def mark (c : ℝ) := (band c).indicator (fun _ => (1:ℝ))

lemma avg_band (c q s : ℝ) : Avg
    (fun t => mark c t * Real.exp (-((q+(t-c))^2/s^2))) (G s q) := by
  let f := fun t => Real.exp (-((q+(t-c))^2/s^2))
  have hi : Continuous f := by unfold f; fun_prop
  have e : (fun t => mark c t * f t) = (band c).indicator f := by
    funext t
    by_cases h : t ∈ band c <;> simp [mark,h]
  change Avg (fun t => mark c t * f t) _
  rw [e]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr hi.integrableOn_Ioc, ?_⟩
  unfold G band
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
      (by linarith only [ell_pos]), ← intervalIntegral.integral_comp_add_left,
    div_mul_cancel₀ _ ell_pos.ne']
  simp only [f, add_sub_cancel_left]

lemma avg_overlap (a b : ℝ) :
    Avg (fun t => mark a t * mark b t) (max (1 - |a-b|/ell) 0) := by
  have he : (fun t => mark a t * mark b t) =
      (band a ∩ band b).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases ha : t ∈ band a <;> by_cases hb : t ∈ band b <;> simp [ha,hb,mark]
  rw [he,band,band,Set.Ioc_inter_Ioc]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr continuous_const.integrableOn_Ioc, ?_⟩
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
    smul_eq_mul,mul_one,max_mul_of_nonneg _ _ ell_pos.le,zero_mul,sub_mul,one_mul,
    div_mul_cancel₀ _ ell_pos.ne']
  congr 1
  rcases le_total a b with hab|hab
  · rw [min_eq_left (by linarith),max_eq_right (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith),max_eq_left (by linarith),
      abs_of_nonneg (by linarith)]
    ring

lemma avg_gauss (c : ℝ) {s : ℝ} (hs : 0 < s) :
    Avg (fun t => Real.exp (-(3/(2*s^2))*(c+t)^2)) (s * Real.sqrt (2*Real.pi/3) / ell) := by
  have hb : 0 < 3/(2*s^2) := by positivity
  refine ⟨(integrable_exp_neg_mul_sq hb).comp_add_left c,?_⟩
  rw [integral_add_left_eq_self (fun t => Real.exp (-(3/(2*s^2))*t^2)) c,integral_gaussian,
    div_mul_cancel₀ _ ell_pos.ne',show Real.pi / (3/(2*s^2)) = s^2*(2*Real.pi/3) by field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]

end Peng.Cert
