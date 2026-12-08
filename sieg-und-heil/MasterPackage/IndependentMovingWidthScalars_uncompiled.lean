import MasterPackage.IndependentBoundaryGapEstimate_uncompiled
import LanglandsAssembly.AHVRPNTCompactCorrection

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentMovingWidthScalars

open LanglandsAssembly AHVRPNTSharpCutoff

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
For A<=X<=2A and X-A<=K sqrt(A), with log(A)>=1, the actual
moving width b_X=(sqrt(log X))^-1 satisfies
  0<=b_A-b_X<=K/(2 sqrt(A) (sqrt(log A))^3).
The damping estimates below give an O(K/sqrt(log A)) budget
for both prime-cutoff variation and horizontal variation.
-/

def logRoot (A : ℕ) : ℝ := Real.sqrt (Real.log (A : ℝ))

theorem logRoot_sq {A : ℕ} (h : 1 ≤ Real.log (A : ℝ)) :
    logRoot A ^ 2 = Real.log (A : ℝ) :=
  Real.sq_sqrt (by linarith)

theorem logRoot_ge_one {A : ℕ} (h : 1 ≤ Real.log (A : ℝ)) :
    1 ≤ logRoot A := by
  unfold logRoot
  simpa using Real.sqrt_le_sqrt h

theorem logRoot_tendsto_atTop : Tendsto logRoot atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem logRoot_inv_tendsto_zero :
    Tendsto (fun A : ℕ => (logRoot A)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp logRoot_tendsto_atTop

theorem log_difference_le {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    Real.log x - Real.log a ≤ (x-a)/a := by
  have hx : 0 < x := ha.trans_le hax
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  have he : x/a-1=(x-a)/a := by field_simp [ha.ne'] <;> ring
  rwa [he] at h

theorem LOG_ROOT_COMPARISON (A X : ℕ) (hA : 1 ≤ A)
    (hLog : 1 ≤ Real.log (A : ℝ)) (hAX : A ≤ X) (hXA : X ≤ 2*A) :
    logRoot A ≤ logRoot X ∧ logRoot X ≤ 2*logRoot A := by
  have ha : 0 < (A : ℝ) := by exact_mod_cast (show 0<A by omega)
  have hx : 0 < (X : ℝ) := ha.trans_le (by exact_mod_cast hAX)
  have hlog := Real.log_le_log ha (by exact_mod_cast hAX : (A : ℝ) ≤ X)
  have hlog2 : Real.log (X : ℝ) ≤ 2*Real.log (A : ℝ) := by
    calc
      _ ≤ Real.log (2*(A : ℝ)) := Real.log_le_log hx (by exact_mod_cast hXA)
      _ = Real.log 2 + Real.log (A : ℝ) := Real.log_mul (by norm_num) ha.ne'
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  constructor
  · exact Real.sqrt_le_sqrt hlog
  · have hsA := logRoot_sq hLog
    have hsX := logRoot_sq (hLog.trans hlog)
    have hu := logRoot_ge_one hLog
    have hv : 0 ≤ logRoot X := Real.sqrt_nonneg _
    by_contra! hbad
    have hsq := mul_self_lt_mul_self (show 0 ≤ 2*logRoot A by linarith) hbad
    nlinarith only [hsA,hsX,hlog2,hsq,hLog]

theorem MOVING_WIDTH_FRAME (A X : ℕ) (K : ℝ)
    (hA : 1 ≤ A) (hLog : 1 ≤ Real.log (A : ℝ))
    (hAX : A ≤ X) (hXA : X ≤ 2*A)
    (hK : 0 ≤ K) (hgap : (X : ℝ)-(A : ℝ) ≤ K*Real.sqrt (A : ℝ)) :
    0 < width X ∧ width X ≤ width A ∧
      1/(2*logRoot A) ≤ width X ∧
      width A-width X ≤ K/(2*Real.sqrt (A : ℝ)*logRoot A^3) := by
  let u := logRoot A
  let v := logRoot X
  have h := LOG_ROOT_COMPARISON A X hA hLog hAX hXA
  have hu1 : 1≤u := logRoot_ge_one hLog
  have hu : 0<u := by linarith
  have hv : 0<v := hu.trans_le h.1
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hs : 0<Real.sqrt (A:ℝ) := Real.sqrt_pos.2 ha
  have hv2 : v≤2*u := h.2
  have huv : u≤v := h.1
  change 0<v⁻¹ ∧ v⁻¹≤u⁻¹ ∧ 1/(2*u)≤v⁻¹ ∧
    u⁻¹-v⁻¹≤K/(2*Real.sqrt (A:ℝ)*u^3)
  refine ⟨inv_pos.mpr hv,inv_le_inv_of_le hu huv,?_,?_⟩
  · rw [← one_div v]
    exact div_le_div_of_nonneg_left (by norm_num) hv hv2
  have hsA : u^2=Real.log (A:ℝ) := logRoot_sq hLog
  have hlog := Real.log_le_log ha (by exact_mod_cast hAX : (A:ℝ)≤X)
  have hsX : v^2=Real.log (X:ℝ) := logRoot_sq (hLog.trans hlog)
  have hd : 0≤Real.log (X:ℝ)-Real.log (A:ℝ) := sub_nonneg.mpr hlog
  have hD : 0<u*v*(u+v) := by positivity
  have hden : 2*u^3≤u*v*(u+v) := by
    have h1 := mul_le_mul_of_nonneg_left huv hu.le
    have h2 := mul_le_mul h1 (show 2*u≤u+v by linarith) (by positivity) (by positivity)
    nlinarith only [h2]
  have hid : u⁻¹-v⁻¹=(Real.log (X:ℝ)-Real.log (A:ℝ))/(u*v*(u+v)) := by
    rw [←hsX,←hsA]
    field_simp [hu.ne',hv.ne',ne_of_gt (show 0<u+v by positivity)] <;> ring
  rw [hid]
  calc
    _ ≤ (Real.log (X:ℝ)-Real.log (A:ℝ))/(2*u^3) :=
      div_le_div_of_nonneg_left hd (by positivity) hden
    _ ≤ (((X:ℝ)-(A:ℝ))/(A:ℝ))/(2*u^3) :=
      div_le_div_of_nonneg_right (log_difference_le ha (by exact_mod_cast hAX)) (by positivity)
    _ ≤ ((K*Real.sqrt (A:ℝ))/(A:ℝ))/(2*u^3) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hgap ha.le) (by positivity)
    _ = _ := by
      have he := Real.sq_sqrt ha.le
      field_simp [ha.ne',hu.ne',hs.ne']
      nlinarith only [he]

/-- Difference of real damping factors, obtained without differentiating
a finite arithmetic sum. -/
theorem HORIZONTAL_DAMPING_DIFFERENCE (l b c : ℝ)
    (hl : 0≤l) (hbc : b≤c) :
    |Real.exp (-b*l)-Real.exp (-c*l)| ≤
      (c-b)*l*Real.exp (-b*l) := by
  have he : Real.exp (-c*l)≤Real.exp (-b*l) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hbc) hl])
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  have heq : Real.exp (-c*l)=Real.exp (-b*l)*Real.exp (-(c-b)*l) := by
    rw [←Real.exp_add]
    congr 1 <;> ring
  rw [heq]
  have h := Real.add_one_le_exp (-(c-b)*l)
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-b*l)).le
  nlinarith only [hh]

theorem LOG_DAMPED_LE (l b : ℝ) (hl : 0≤l) (hb : 0<b) :
    l*Real.exp (-b*l)≤1/b := by
  have hh := Real.add_one_le_exp (b*l)
  have h : b*l≤Real.exp (b*l) := by linarith
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-b*l)).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at h'
  apply (le_div_iff₀ hb).mpr
  nlinarith only [h']

theorem LOG_SQUARE_DAMPED_LE (l b : ℝ) (hl : 0≤l) (hb : 0<b) :
    l^2*Real.exp (-b*l)≤4/b^2 := by
  have h := LOG_DAMPED_LE l (b/2) hl (half_pos hb)
  have hnon : 0≤l*Real.exp (-(b/2)*l) := by positivity
  have hs := mul_le_mul h h hnon (by positivity)
  have he : Real.exp (-(b/2)*l)*Real.exp (-(b/2)*l)=Real.exp (-b*l) := by
    rw [←Real.exp_add]
    congr 1 <;> ring
  calc
    _ = (l*Real.exp (-(b/2)*l))*(l*Real.exp (-(b/2)*l)) := by rw [←he]; ring
    _ ≤ (1/(b/2))*(1/(b/2)) := hs
    _ = _ := by field_simp [hb.ne'] <;> ring

/-- At the left endpoint of a short gap the moving damping absorbs the
whole logarithmic growth of the newly included terms. -/
theorem LOG_FACTOR_EXP_HALF_LE (u : ℝ) (hu : 1≤u) :
    (2*u^2+1)*Real.exp (-u/2) ≤ 648/u := by
  have hu0 : 0<u := by linarith
  have h1 : u/6≤Real.exp (u/6) := by linarith [Real.add_one_le_exp (u/6)]
  have hp := pow_le_pow_left₀ (show 0≤u/6 by positivity) h1 3
  have he : Real.exp (u/6)^3=Real.exp (u/2) := by
    rw [←Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  rw [he] at hp
  have hex : u^3≤216*Real.exp (u/2) := by nlinarith only [hp]
  have hu3 : u*(2*u^2+1)≤3*u^3 := by
    have hsq : 1≤u^2 := by nlinarith [sq_nonneg (u-1)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hu0.le]
  have h := mul_le_mul_of_nonneg_right (hu3.trans (by linarith only [hex] : 3*u^3≤648*Real.exp (u/2)))
    (Real.exp_pos (-u/2)).le
  have he' : Real.exp (u/2)*Real.exp (-u/2)=1 := by rw [←Real.exp_add]; simp
  apply (le_div_iff₀ hu0).mpr
  calc
    _ = u*(2*u^2+1)*Real.exp (-u/2) := by ring
    _ ≤ (648*Real.exp (u/2))*Real.exp (-u/2) := h
    _ = _ := by rw [mul_assoc,he',mul_one]

#print axioms MOVING_WIDTH_FRAME
#print axioms HORIZONTAL_DAMPING_DIFFERENCE
#print axioms LOG_SQUARE_DAMPED_LE
#print axioms LOG_FACTOR_EXP_HALF_LE

end MasterPackage.IndependentMovingWidthScalars
