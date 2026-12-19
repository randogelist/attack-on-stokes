import OZDI_asym.Density
import OZDI_asym.Growth
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum

/-!
# Integer tests in a growing square of translated odd-zeta jets

Use the original Index, shiftedJet and value. The coefficient norm is taken
before centering. The strict lower bound is measured in absolute value.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter
open scoped Topology

abbrev IntTest := MvPolynomial Index ℤ

def liftTest (P : IntTest) : Test :=
  MvPolynomial.map (Int.castRingHom ℂ) P

theorem liftTest_ne_zero {P : IntTest} (hp : P ≠ 0) : liftTest P ≠ 0 := by
  have hi : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h
    change (a : ℂ) = (b : ℂ) at h
    exact Int.cast_injective h
  intro h
  apply hp
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) hi
  rw [map_zero]
  exact h

def complexHeight (P : Test) : ℝ := by
  classical
  exact if h : P.support.Nonempty then
    P.support.sup' h (fun d => ‖P.coeff d‖) else 0

theorem complexHeight_pos {P : Test} (hp : P ≠ 0) : 0 < complexHeight P := by
  classical
  have h := MvPolynomial.support_nonempty.mpr hp
  unfold complexHeight
  rw [dif_pos h]
  obtain ⟨d, hd⟩ := h
  exact lt_of_lt_of_le (norm_pos_iff.mpr (MvPolynomial.mem_support_iff.mp hd))
    (Finset.le_sup' (fun e => ‖P.coeff e‖) hd)

def degreeAt (r : ℕ) : ℕ :=
  ⌊Real.sqrt (Real.log (Real.log (r : ℝ)))⌋₊

structure Box where
  degree : ℕ → ℕ
  height : ℕ → ℝ
  base : ℕ → ℝ
  first : ℕ

/-- At each site both labels and the total degree use the same cutoff. -/
def movingBox : Box where
  degree := degreeAt
  height r := Real.exp ((r : ℝ) / Real.log r)
  base r := 1 / Real.log r
  first := 3

/-- For an interval of length N, freeze the box before choosing the start. -/
def intervalBox (N : ℕ) : Box where
  degree _ := degreeAt N
  height _ := Real.exp (Real.sqrt N)
  base _ := 1 / Real.log N
  first := 1

def Admissible (b : Box) (r : ℕ) (P : IntTest) : Prop :=
  b.first ≤ r ∧ P ≠ 0 ∧ P.totalDegree ≤ b.degree r ∧
  (∀ i ∈ P.vars, i.1 ≤ b.degree r ∧ i.2 ≤ b.degree r) ∧
  complexHeight (liftTest P) ≤ b.height r

def margin (b : Box) (r : ℕ) (P : IntTest) : ℝ :=
  complexHeight (liftTest P) * b.base r ^ r

/-- The witness may change with r. A site with several witnesses counts once. -/
def Fails (b : Box) (r : ℕ) : Prop :=
  ∃ P : IntTest, Admissible b r P ∧ ‖value (liftTest P) r‖ ≤ margin b r P

theorem clears_iff (b : Box) (r : ℕ) :
    ¬ Fails b r ↔ ∀ P, Admissible b r P → margin b r P < ‖value (liftTest P) r‖ := by
  unfold Fails
  simp only [not_exists, not_and, not_le]

theorem nonzero_at_good_shift {r : ℕ} (hr : ¬ Fails movingBox r)
    {P : IntTest} (h : Admissible movingBox r P) :
    value (liftTest P) r ≠ 0 := by
  have h1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (le_trans (by decide : 1 ≤ 3) h.1)
  have hh := complexHeight_pos (liftTest_ne_zero h.2.1)
  have hbase : 0 ≤ movingBox.base r :=
    div_nonneg zero_le_one (Real.log_nonneg h1)
  exact norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg hh.le (pow_nonneg hbase r))
    ((clears_iff movingBox r).mp hr P h))

/-- The checked first-coefficient limit already gives the stronger logarithmic
margin for each fixed polynomial. It provides no common quantitative cutoff. -/
theorem fixed_log_margin {P : Test} (hp : P ≠ 0) :
    ∀ᶠ r : ℕ in atTop, complexHeight P * (1 / Real.log (r : ℝ)) ^ r < ‖value P r‖ := by
  obtain ⟨k, _, hk, ht⟩ := leading hp
  have hkpos : 0 < point k := by unfold point; positivity
  have hlog : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun r : ℕ => 1 / Real.log (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hs : Tendsto (fun r : ℕ => complexHeight P * (1 / 2 : ℝ) ^ r) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (complexHeight P)
  have hpos := norm_pos_iff.mpr hk
  have hbase : (0 : ℝ) < (1 / 2) * point k := by positivity
  filter_upwards [hlog.eventually_gt_atTop 0, hb.eventually (gt_mem_nhds hbase),
    hs.eventually (gt_mem_nhds (half_pos hpos)),
    ht.norm.eventually (lt_mem_nhds (half_lt_self hpos))] with r hr hbr hs' ht'
  have hr' : 0 < Real.log (r : ℝ) := hr
  have hbr' : 1 / Real.log (r : ℝ) < 1 / 2 * point k := hbr
  have hu : complexHeight P * (1 / 2 : ℝ) ^ r < ‖value P r / (point k : ℂ) ^ r‖ :=
    lt_trans hs' ht'
  rw [norm_div, norm_pow, Complex.norm_of_nonneg hkpos.le] at hu
  calc
    _ ≤ complexHeight P * ((1 / 2 : ℝ) * point k) ^ r :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg zero_le_one hr'.le) hbr'.le r) (complexHeight_pos hp).le
    _ < _ := by
      rw [mul_pow, ← mul_assoc]
      exact (lt_div_iff₀ (pow_pos hkpos r)).mp hu

theorem finite_log_margin (S : Finset IntTest) :
    ∀ᶠ r : ℕ in atTop, ∀ P ∈ S, P ≠ 0 →
      margin movingBox r P < ‖value (liftTest P) r‖ := by
  apply (eventually_all_finset S
    (p := fun P r => P ≠ 0 → margin movingBox r P < ‖value (liftTest P) r‖)).mpr
  intro P _
  by_cases hp : P = 0
  · exact Eventually.of_forall fun _ h => False.elim (h hp)
  · exact (fixed_log_margin (liftTest_ne_zero hp)).mono fun _ h _ => h

end Secondgen.Admission.OZDIAsym.DensityOne

end
