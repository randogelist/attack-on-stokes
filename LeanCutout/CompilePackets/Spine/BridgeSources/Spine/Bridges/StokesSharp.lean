import Spine.Bridges.StokesPulse
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace AttackOnStokes.Bridges.StokesSharp
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section
variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

abbrev Z (V F : Type*) := WithLp 2 (V × F)

def input {ν : ℝ} (a : V) (f : F) : Z V F := WithLp.toLp 2 (a,(Real.sqrt ν)⁻¹ • f)

def read (ν : ℝ) : Z V F →L[ℝ] V × F :=
  let r := (WithLp.prodContinuousLinearEquiv 2 ℝ V F).toContinuousLinearMap
  (((ContinuousLinearMap.fst ℝ V F).prod ((Real.sqrt ν) • ContinuousLinearMap.snd ℝ V F))).comp r

theorem read_input {ν : ℝ} (hν : 0 < ν) (a : V) (f : F) : read ν (input (ν:=ν) a f) = (a,f) := by
  change (a,Real.sqrt ν • ((Real.sqrt ν)⁻¹ • f)) = _
  rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hν).ne',one_smul]

theorem input_sq {ν : ℝ} (hν : 0 < ν) (a : V) (f : F) : ‖input (ν:=ν) a f‖^2 = ‖a‖^2+‖f‖^2/ν := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪a,a⟫_ℝ + ⟪(Real.sqrt ν)⁻¹ • f,(Real.sqrt ν)⁻¹ • f⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,Real.sq_sqrt hν.le]
  ring

theorem input_read {ν : ℝ} (hν : 0 < ν) (z : Z V F) : input (ν:=ν) (read ν z).1 (read ν z).2 = z := by
  apply WithLp.ofLp_injective; change (z.ofLp.1,(Real.sqrt ν)⁻¹ • (Real.sqrt ν • z.ofLp.2)) = _
  rw [smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.mpr hν).ne',one_smul]

def weighted (ν : ℝ) (L : V × F →L[ℝ] V) : Z V F →L[ℝ] V := L.comp (read ν)

def weightedSq (ν : ℝ) (L : V × F →L[ℝ] V) : ℝ := ‖weighted ν L‖^2

/-- Sharp upper and matching limiting lower tests compute the actual
continuous linear operator norm on the weighted Hilbert sum. -/
theorem norm_sq {T t ν : ℝ} (ht : t ∈ Icc 0 T) (hν : 0 < ν)
    (L : V × StokesGraph.TimeField V T →L[ℝ] V) (J : V →L[ℝ] V)
    (hJ : ∀ a, ‖J a‖ ≤ ‖a‖)
    (upper : ∀ a f, ‖L (a,f)‖^2 ≤ (1+ν*t)*(‖a‖^2+‖f‖^2/ν))
    (K : ℝ) (trial : ∀ ε > 0, ∃ a : V, ‖a‖=1 ∧
      ‖J (L (a,StokesPulse.forcing T t (ν • J a))) - (1+ν*t) • a‖ ≤ K*ε^2) :
    weightedSq ν L = 1+ν*t := by
  let A := L.comp (read ν)
  let c := 1+ν*t
  have hc : 0 < c := by dsimp [c]; have := ht.1; positivity
  have hu : ‖A‖ ≤ Real.sqrt c := by
    apply A.opNorm_le_bound (Real.sqrt_nonneg _) ; intro z
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hc.le]
    have hh := upper (read ν z).1 (read ν z).2
    rw [← input_sq hν,input_read hν] at hh
    exact hh
  have low (ε : ℝ) (hε : 0 < ε) : c ≤ ‖A‖ * Real.sqrt c + K*ε^2 := by
    obtain ⟨a,ha,he⟩ := trial ε hε
    let f := StokesPulse.forcing T t (ν • J a)
    let z := input (ν:=ν) a f
    have hz : ‖z‖ ≤ Real.sqrt c := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hc.le,input_sq hν,ha,StokesPulse.forcing_sq ht,norm_smul,Real.norm_of_nonneg hν.le,mul_pow]
      have h := pow_le_pow_left₀ (norm_nonneg _) ((hJ a).trans_eq ha) 2
      have hh := mul_le_mul_of_nonneg_left h (show 0≤ν*t from mul_nonneg hν.le ht.1)
      dsimp [c]; field_simp; nlinarith
    have hn : ‖L (a,f)‖ ≤ ‖A‖ * Real.sqrt c := by
      have hz0 : A z = L (a,f) := congrArg L (read_input hν a f)
      rw [← hz0]; exact (A.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    have hg : ‖c • a‖ ≤ ‖J (L (a,f))‖ + K*ε^2 := by
      have nh : ‖c • a-J (L (a,f))‖ ≤ K*ε^2 := by rw [norm_sub_rev]; exact he
      calc
        ‖c • a‖ = ‖J (L (a,f)) + (c • a-J (L (a,f)))‖ := by congr 1; abel
        _ ≤ ‖J (L (a,f))‖+‖c • a-J (L (a,f))‖ := norm_add_le _ _
        _ ≤ ‖J (L (a,f))‖+K*ε^2 := add_le_add le_rfl nh
    rw [norm_smul,Real.norm_of_nonneg hc.le,ha,mul_one] at hg
    linarith [(hJ (L (a,f))).trans hn]
  have hl : c ≤ ‖A‖*Real.sqrt c := by
    have lim : Tendsto (fun ε : ℝ => ‖A‖*Real.sqrt c + K*ε^2) (𝓝[>] 0) (𝓝 (‖A‖*Real.sqrt c)) := by
      have h : Continuous fun ε : ℝ => ‖A‖*Real.sqrt c + K*ε^2 := by fun_prop
      simpa using (h.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with ε hε
    exact low ε hε
  have hs : Real.sqrt c ≤ ‖A‖ := by
    by_contra! h; nlinarith only [hl,Real.sq_sqrt hc.le,mul_pos (sub_pos.mpr h) (Real.sqrt_pos.mpr hc)]
  change ‖A‖^2=c; rw [le_antisymm hu hs,Real.sq_sqrt hc.le]

#print axioms norm_sq
end
end AttackOnStokes.Bridges.StokesSharp
