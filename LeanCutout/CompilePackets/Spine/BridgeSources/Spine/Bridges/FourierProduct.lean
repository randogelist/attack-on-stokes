import Spine.Bridges.FourierShell
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

namespace AttackOnStokes.Bridges.FourierProduct

open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

private theorem sqCauchy {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) (f g : Ω → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂m)^2 ≤ (∫⁻ x, (f x)^2 ∂m) * (∫⁻ x, (g x)^2 ∂m) := by
  have h := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable) 2
  simpa only [Pi.mul_apply,ENNReal.rpow_two,one_div,mul_pow,← Nat.cast_ofNat (R := ℝ) (n := 2),
    ENNReal.rpow_inv_natCast_pow (by decide : (2 : ℕ) ≠ 0),ENNReal.rpow_natCast] using h

def convolutionPart (μ : Measure G) (K : G → G → ℝ≥0∞) (a b : G → ℝ≥0∞) (z : G) :=
  ∫⁻ x, a x * b (z-x) * K z x ∂μ

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- When one input is the smallest frequency, integrate the squared
weighted kernel at fixed output. Tonelli and translation invariance
then leave the two independent input energies. -/
theorem boundAtOutput (K : G → G → ℝ≥0∞) (a b : G → ℝ≥0∞) (C : ℝ≥0∞)
    (hk : Measurable (Function.uncurry K)) (ha : Measurable a) (hb : Measurable b)
    (row : ∀ z, (∫⁻ x, K z x ^2 ∂μ) ≤ C) :
    (∫⁻ z, (convolutionPart μ K a b z)^2 ∂μ) ≤ C * (∫⁻ x,a x^2 ∂μ) * ∫⁻ y,b y^2 ∂μ := by
  have hm : Measurable (fun z : G × G => (a z.2)^2 * (b (z.1-z.2))^2) := by fun_prop
  have hb' (x : G) : (∫⁻ z, b (z-x)^2 ∂μ) = ∫⁻ y,b y^2 ∂μ := lintegral_sub_right_eq_self (fun y => b y^2) _
  calc
    _ ≤ ∫⁻ z, C * (∫⁻ x, a x ^ 2 * b (z-x)^2 ∂μ) ∂μ := by
      apply lintegral_mono; intro z
      have hh := sqCauchy μ (fun x => a x * b (z-x)) (K z) (by fun_prop)
        (hk.comp (measurable_const.prodMk measurable_id))
      change (∫⁻ x, a x * b (z-x) * K z x ∂μ)^2 ≤ _
      calc
        _ ≤ _ := hh
        _ ≤ _ := by simp only [mul_pow]; rw [mul_comm C]; gcongr; exact row z
    _ = _ := by
      rw [lintegral_const_mul C hm.lintegral_prod_right',lintegral_lintegral_swap (f := fun z x => a x^2 * b (z-x)^2) hm.aemeasurable]
      have eq (x : G) : (∫⁻ z, a x^2 * b (z-x)^2 ∂μ) = a x^2 * ∫⁻ y,b y^2 ∂μ := by
        rw [lintegral_const_mul _ (show Measurable (fun z => b (z-x)^2) by fun_prop),hb']
      simp_rw [eq]
      rw [lintegral_mul_const _ (ha.pow_const _),mul_assoc]

omit [μ.IsAddRightInvariant] in
/-- When the output is the smallest frequency, interchange the direction
of the squared-kernel estimate. This handles the dimension-two endpoint
without an infinite logarithmic tail. -/
theorem boundAtInput (K : G → G → ℝ≥0∞) (a b : G → ℝ≥0∞) (C : ℝ≥0∞)
    (hk : Measurable (Function.uncurry K)) (ha : Measurable a) (hb : Measurable b)
    (col : ∀ x, (∫⁻ z, K z x^2 ∂μ) ≤ C) :
    (∫⁻ z, (convolutionPart μ K a b z)^2 ∂μ) ≤ C * (∫⁻ x,a x^2 ∂μ) * ∫⁻ y,b y^2 ∂μ := by
  have hm : Measurable (fun z : G × G => a z.2 ^2 * K z.1 z.2 ^2) :=
    ((ha.comp measurable_snd).pow_const _).mul (hk.pow_const _)
  let M := ∫⁻ y,b y^2 ∂μ
  calc
    _ ≤ ∫⁻ z, (∫⁻ x, a x^2 * K z x^2 ∂μ) * M ∂μ := by
      apply lintegral_mono; intro z
      have hmK : Measurable (K z) := hk.comp (measurable_const.prodMk measurable_id)
      have hh := sqCauchy μ (fun x => a x*K z x) (fun x => b (z-x)) (ha.mul hmK) (by fun_prop)
      simpa only [convolutionPart,mul_right_comm (a _) (b _) _,mul_pow,
        lintegral_sub_left_eq_self (fun y => b y^2),M] using hh
    _ = (∫⁻ x, a x^2 * (∫⁻ z, K z x^2 ∂μ) ∂μ) * M := by
      rw [lintegral_mul_const _ hm.lintegral_prod_right',lintegral_lintegral_swap (f := fun z x => a x^2 * K z x^2) hm.aemeasurable]
      congr 1; apply lintegral_congr; intro x
      exact lintegral_const_mul _ ((hk.comp (measurable_id.prodMk measurable_const)).pow_const _)
    _ ≤ (∫⁻ x, a x^2 * C ∂μ) * M := by
      gcongr; exact col _
    _ = _ := by rw [lintegral_mul_const _ (ha.pow_const _),mul_comm _ C]

section Critical
open FourierShell
variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : Measure H} [SFinite m] [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant]

private def ratio (d i j l : ℕ) := radius l ^ d / (radius i ^ (d+1) * radius j ^ (d+1))
private theorem ratio_nonneg (d i j l : ℕ) : 0 ≤ ratio d i j l := by
  dsimp [ratio]; dsimp only [radius]; positivity

private theorem ratio_at_output {i j l : ℕ} (d : ℕ) (hl : l ≤ j+1) :
    ratio d i j l ≤ (2:ℝ)^(d+1) / (radius l * radius i^(d+1)) := by
  have hh := radius_mono hl
  change radius l ≤ (2:ℝ)^(j+1) at hh
  rw [pow_succ] at hh
  change radius l ≤ radius j * 2 at hh
  have hp := pow_le_pow_left₀ (radius_pos l).le hh (d+1)
  rw [mul_pow,pow_succ (radius l)] at hp
  dsimp [ratio]
  rw [div_le_div_iff₀ (by dsimp only [radius]; positivity) (by dsimp only [radius]; positivity)]
  calc
    _ = (radius l^d * radius l)*radius i^(d+1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hp (pow_nonneg (radius_pos i).le _)).trans_eq (by ring)

private theorem ratio_at_input {i j l : ℕ} (d : ℕ) (hl : l ≤ i) (hi : i ≤ j+1) :
    ratio d i j l ≤ (2:ℝ)^(d+1) / radius i^(d+2) := by
  have hh : radius i ≤ radius j * 2 := by simpa [radius,pow_succ] using radius_mono hi
  have hp := pow_le_pow_left₀ (radius_pos i).le hh (d+1)
  rw [mul_pow] at hp
  have h := pow_le_pow_left₀ (radius_pos l).le (radius_mono hl) d
  dsimp [ratio]
  rw [div_le_div_iff₀ (by dsimp only [radius]; positivity) (by dsimp only [radius]; positivity)]
  calc
    _ ≤ radius i^d * radius i^(d+2) := mul_le_mul_of_nonneg_right h (pow_nonneg (radius_pos _).le _)
    _ = radius i^(d+1) * radius i^(d+1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (pow_nonneg (radius_pos _).le _)).trans_eq (by ring)

private def low (z x : H) : Prop := shell x ≤ shell (z-x) ∧ shell x ≤ shell z
private def high (z x : H) : Prop := shell z ≤ shell x ∧ shell z ≤ shell (z-x)
private def kernel (d : ℕ) (z x : H) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (ratio d (shell x) (shell (z-x)) (shell z)))
private def inputPart (d : ℕ) (z x : H) : ℝ≥0∞ := if low z x then kernel d z x else 0
private def outputPart (d : ℕ) (z x : H) : ℝ≥0∞ := if high z x then kernel d z x else 0
omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem kernel_sq (d : ℕ) (z x : H) :
    kernel d z x ^2 = ENNReal.ofReal (ratio d (shell x) (shell (z-x)) (shell z)) := by
  rw [kernel,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (ratio_nonneg ..)]

private theorem measurable_parts (d : ℕ) :
    Measurable (Function.uncurry (inputPart (H := H) d)) ∧ Measurable (Function.uncurry (outputPart (H := H) d)) := by
  have hsub : Measurable (fun z : H × H => shell (z.1-z.2)) := measurable_shell.comp (measurable_fst.sub measurable_snd)
  have ha : Measurable (fun z : H × H => shell z.1) := measurable_shell.comp measurable_fst
  have hb : Measurable (fun z : H × H => shell z.2) := measurable_shell.comp measurable_snd
  have h : Measurable (fun z : H × H => kernel d z.1 z.2) := by
    unfold kernel ratio
    have hr : Measurable radius := measurable_of_countable _
    fun_prop (disch := assumption)
  exact ⟨Measurable.ite ((measurableSet_le hb hsub).inter (measurableSet_le hb ha)) h measurable_const,
    Measurable.ite ((measurableSet_le ha hb).inter (measurableSet_le ha hsub)) h measurable_const⟩

omit [SecondCountableTopology H] [SFinite m] [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant] in
private theorem inputRow (d : ℕ) (C : ℝ≥0∞) (growth : ∀ j, m {x | shell x ≤ j} ≤ C * shellEnergy (d+2) j)
    (z : H) : (∫⁻ x, inputPart d z x ^2 ∂m) ≤ C * ENNReal.ofReal ((2:ℝ)^(d+2)) := by
  let l := shell z
  let D := (2:ℝ)^(d+1) / radius l
  let B := {x : H | shell x ≤ l}
  have mb : MeasurableSet B := measurableSet_le measurable_shell measurable_const
  have hw : Measurable (fun x : H => (shellEnergy (d+1) (shell x))⁻¹) :=
    ((measurable_of_countable (shellEnergy (d+1))).comp measurable_shell).inv
  calc
    _ ≤ ∫⁻ x, B.indicator (fun x => ENNReal.ofReal D * (shellEnergy (d+1) (shell x))⁻¹) x ∂m := by
      apply lintegral_mono; intro x
      change inputPart d z x ^2 ≤ B.indicator _ x
      by_cases h : low z x
      · rw [inputPart,if_pos h,kernel_sq,indicator_of_mem (show x ∈ B from h.2)]
        have hz : l ≤ shell (z-x)+1 := by
          have hh := shell_add_le x (z-x)
          rwa [add_sub_cancel, max_eq_right h.1] at hh
        rw [shellEnergy,← ENNReal.ofReal_inv_of_pos (pow_pos (radius_pos _) _),← ENNReal.ofReal_mul (by dsimp [D]; dsimp only [radius]; positivity)]
        apply ENNReal.ofReal_le_ofReal
        exact (ratio_at_output d hz).trans_eq (by dsimp [D,l]; ring)
      · simp [inputPart,h]
    _ = ENNReal.ofReal D * ∫⁻ x in B, (shellEnergy (d+1) (shell x))⁻¹ ∂m := by
      rw [lintegral_indicator mb,lintegral_const_mul _ hw]
    _ ≤ ENNReal.ofReal D * (C * ENNReal.ofReal (2*radius l)) := by
      gcongr; exact inverseWeightBall d C growth l
    _ = _ := by
      rw [mul_left_comm,← ENNReal.ofReal_mul (by dsimp [D]; dsimp only [radius]; positivity)]
      congr 2
      dsimp [D]; field_simp [ne_of_gt (radius_pos l)]; ring

omit [SecondCountableTopology H] [SFinite m] [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant] in
private theorem outputColumn (d : ℕ) (C : ℝ≥0∞) (growth : ∀ j, m {x | shell x ≤ j} ≤ C * shellEnergy (d+2) j)
    (x : H) : (∫⁻ z, outputPart d z x ^2 ∂m) ≤ C * ENNReal.ofReal ((2:ℝ)^(d+1)) := by
  let i := shell x
  let D := (2:ℝ)^(d+1) / radius i^(d+2)
  let B := {z : H | shell z ≤ i}
  have mb : MeasurableSet B := measurableSet_le measurable_shell measurable_const
  calc
    _ ≤ ∫⁻ z, B.indicator (fun _ => ENNReal.ofReal D) z ∂m := by
      apply lintegral_mono; intro z
      change outputPart d z x ^2 ≤ B.indicator _ z
      by_cases h : high z x
      · rw [outputPart,if_pos h,kernel_sq,indicator_of_mem (show z ∈ B from h.1)]
        have hx : i ≤ shell (z-x)+1 := by
          have hh := shell_add_le z (-(z-x))
          rw [shell_neg,max_eq_right h.2] at hh
          simpa using hh
        exact ENNReal.ofReal_le_ofReal (ratio_at_input d h.1 hx)
      · simp [outputPart,h]
    _ = ENNReal.ofReal D * m B := by rw [lintegral_indicator mb,setLIntegral_const]
    _ ≤ ENNReal.ofReal D * (C * shellEnergy (d+2) i) := by gcongr; exact growth i
    _ = _ := by
      rw [mul_left_comm,shellEnergy,← ENNReal.ofReal_mul (by dsimp [D]; dsimp only [radius]; positivity)]
      congr 2; dsimp [D]; field_simp [ne_of_gt (radius_pos i)]


omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem cover (d : ℕ) (z x : H) :
    kernel d z x ≤ inputPart d z x + inputPart d z (z-x) + outputPart d z x := by
  have flip : kernel d z (z-x) = kernel d z x := by simp [kernel,ratio,mul_comm]
  by_cases a : low z x
  · rw [inputPart,if_pos a]; exact le_add_right (le_add_right le_rfl)
  by_cases b : low z (z-x)
  · rw [inputPart,if_neg a,zero_add,inputPart,if_pos b,flip]; exact le_add_right le_rfl
  have c : high z x := by simp only [low,sub_sub_cancel] at a b; unfold high; omega
  rw [outputPart,if_pos c]; exact le_add_left le_rfl

private theorem sqSum (x y z : ℝ≥0∞) : (x+y+z)^2 ≤ 9*(x^2+y^2+z^2) := by
  let M := max x (max y z)
  have a : x ≤ M := le_max_left _ _
  have b : y ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have c : z ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h : M^2 ≤ x^2+y^2+z^2 := by
    rcases le_total y z with e|e
    · simp only [M,max_eq_right e]
      rcases le_total x z with i|i
      · rw [max_eq_right i]; exact le_add_left le_rfl
      · rw [max_eq_left i]; exact le_add_right (le_add_right le_rfl)
    · simp only [M,max_eq_left e]
      rcases le_total x y with i|i
      · rw [max_eq_right i]; exact le_add_right (le_add_left le_rfl)
      · rw [max_eq_left i]; exact le_add_right (le_add_right le_rfl)
  calc
    _ ≤ (M+M+M)^2 := by gcongr
    _ = 9*M^2 := by ring
    _ ≤ _ := by gcongr

omit [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant] in
private theorem measurablePart (K : H → H → ℝ≥0∞) (hf : Measurable (Function.uncurry K))
    {a b : H → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    Measurable (convolutionPart m K a b) :=
  (((ha.comp measurable_snd).mul (hb.comp (measurable_fst.sub measurable_snd))).mul hf).lintegral_prod_right'

private theorem totalEnergy (d : ℕ) (C : ℝ≥0∞) (growth : ∀ j, m {x | shell x ≤ j} ≤ C*shellEnergy (d+2) j)
    (a b : H → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ z, (convolutionPart m (kernel d) a b z)^2 ∂m) ≤
      (9*(C*ENNReal.ofReal ((2:ℝ)^(d+2)) + C*ENNReal.ofReal ((2:ℝ)^(d+2)) + C*ENNReal.ofReal ((2:ℝ)^(d+1)))) *
      (∫⁻ x, a x^2 ∂m) * ∫⁻ y,b y^2 ∂m := by
  let p := convolutionPart m (inputPart d) a b
  let q := convolutionPart m (inputPart d) b a
  let r := convolutionPart m (outputPart d) a b
  obtain ⟨hl,hh⟩ := measurable_parts (H:=H) d
  have hm (z : H) : convolutionPart m (kernel d) a b z ≤ p z + q z + r z := by
    have flip : (∫⁻ x, a x * b (z-x) * inputPart d z (z-x) ∂m) = q z := by
      simpa only [q,convolutionPart,sub_sub_cancel,mul_comm (b _) (a _)] using
        (lintegral_sub_left_eq_self (μ:=m) (fun y => b y*a (z-y)*inputPart d z y) z)
    have h1 : Measurable (inputPart d z) := hl.comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable (outputPart d z) := hh.comp (measurable_const.prodMk measurable_id)
    have hf : Measurable (fun x => a x * b (z-x)) := ha.mul (hb.comp (measurable_const.sub measurable_id))
    calc
      _ ≤ ∫⁻ x, a x * b (z-x)*(inputPart d z x + inputPart d z (z-x) + outputPart d z x) ∂m := by
        apply lintegral_mono; intro x; exact mul_le_mul_right (cover d z x) _
      _ = _ := by
        simp_rw [mul_add]
        have hfirst : Measurable (fun x => a x*b (z-x)*inputPart d z x) := hf.mul h1
        have hboth : Measurable (fun x => a x*b (z-x)*inputPart d z x + a x*b (z-x)*inputPart d z (z-x)) :=
          hfirst.add (hf.mul (h1.comp (measurable_const.sub measurable_id)))
        rw [lintegral_add_left hboth,lintegral_add_left hfirst,flip]; rfl
  have mp : Measurable p := measurablePart _ hl ha hb
  have mq : Measurable q := measurablePart _ hl hb ha
  have mr : Measurable r := measurablePart _ hh ha hb
  have hp := boundAtOutput (μ:=m) (inputPart d) a b _ hl ha hb (inputRow d C growth)
  have hq := boundAtOutput (μ:=m) (inputPart d) b a _ hl hb ha (inputRow d C growth)
  have hr := boundAtInput (μ:=m) (outputPart d) a b _ hh ha hb (outputColumn d C growth)
  calc
    _ ≤ ∫⁻ z, 9*(p z^2+q z^2+r z^2) ∂m :=
      lintegral_mono (fun z => (pow_le_pow_left' (hm z) 2).trans (sqSum ..))
    _ = 9*((∫⁻ z,p z^2 ∂m)+(∫⁻ z,q z^2 ∂m)+(∫⁻ z,r z^2 ∂m)) := by
      have m1 : Measurable (fun z => p z^2) := mp.pow_const _
      have m2 : Measurable (fun z => p z^2+q z^2) := m1.add (mq.pow_const _)
      have m3 : Measurable (fun z => p z^2+q z^2+r z^2) := m2.add (mr.pow_const _)
      rw [lintegral_const_mul 9 m3,lintegral_add_left m2,lintegral_add_left m1]
    _ ≤ 9*((_)+(_)+(_)) := mul_le_mul_right (add_le_add (add_le_add hp hq) hr) _
    _ = _ := by ring

/-- Weight of the dyadic inhomogeneous Sobolev norm at twice the order. -/
def weight (e : ℕ) (x : H) := ENNReal.ofReal (Real.sqrt (radius (shell x)^e))

omit [SecondCountableTopology H] in
private theorem measurable_weight (e : ℕ) : Measurable (weight (H:=H) e) :=
  (measurable_of_countable (fun j => ENNReal.ofReal (Real.sqrt (radius j^e)))).comp measurable_shell

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem cancelWeight (d : ℕ) (z x : H) :
    weight (d+1) x * weight (d+1) (z-x) * kernel d z x = weight d z := by
  unfold weight kernel ratio
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ← Real.sqrt_mul (pow_nonneg (radius_pos _).le _),← Real.sqrt_mul (mul_nonneg (pow_nonneg (radius_pos _).le _) (pow_nonneg (radius_pos _).le _))]
  congr 2
  field_simp [ne_of_gt (radius_pos (shell x)),ne_of_gt (radius_pos (shell (z-x)))]

/-- At the critical order s=(n-2)/2, the product of two fields of order
s+1/2 has order s. The integral is the actual Fourier convolution
on the frequency group; the constant is independent of spectral truncation. -/
theorem criticalProduct (d : ℕ) (C : ℝ≥0∞) (growth : ∀ j, m {x | shell x ≤ j} ≤ C*shellEnergy (d+2) j)
    {f g : H → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, (weight d z * ∫⁻ x, f x * g (z-x) ∂m)^2 ∂m) ≤
      (9*(C*ENNReal.ofReal ((2:ℝ)^(d+2)) + C*ENNReal.ofReal ((2:ℝ)^(d+2)) + C*ENNReal.ofReal ((2:ℝ)^(d+1)))) *
      (∫⁻ x, (weight (d+1) x*f x)^2 ∂m) * ∫⁻ y,(weight (d+1) y*g y)^2 ∂m := by
  let a := fun x => weight (d+1) x * f x
  let b := fun x => weight (d+1) x * g x
  convert totalEnergy d C growth a b ((measurable_weight _).mul hf) ((measurable_weight _).mul hg) using 1
  apply lintegral_congr; intro z; congr 1
  have hm : Measurable (fun x => f x * g (z-x)) := hf.mul (hg.comp (measurable_const.sub measurable_id))
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr; intro x
  rw [← cancelWeight d z x]; dsimp [a,b]; ring

end Critical
end
end AttackOnStokes.Bridges.FourierProduct
