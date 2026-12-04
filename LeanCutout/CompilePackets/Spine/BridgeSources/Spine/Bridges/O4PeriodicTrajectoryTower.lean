import Spine.Bridges.O4PeriodicGlobalOrbit
import Spine.Bridges.FourierProjection

/-! # O4: radial global force moments and coherent trajectory tower

The directional derivatives are actual half-line Bochner witnesses.
Use the even directional derivatives and a bounded real even Fourier
symbol to recover each radial moment. This avoids inferring global
integrability from slice-wise membership.

Every already admitted smooth datum has a unique compatible trajectory
in all weighted Hilbert graph coordinates. This is persistence on the
existing admitted domain, not universal admission. Smooth dependence
in the trajectory tower and physical nonlinear readout remain separate.
Source candidate, not a native compiler receipt.
-/
namespace AttackOnStokes.Bridges.O4PeriodicTrajectoryTower

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open O4PeriodicHalfLine O4PeriodicDataTower O4PeriodicGlobalOrbit
open scoped ENNReal Interval Topology ContDiff InnerProductSpace BigOperators ComplexConjugate

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable (q : ℕ)

private abbrev halfMeasure : Measure ℝ := volume.restrict (Ici (0:ℝ))

/-- The actual angular frequency radius of the homogeneous nonzero
lattice model. It is at least one, including in dimension two. -/
def rho (k : Lattice (q+2)) : ℝ := Real.sqrt ((model q).m k)

theorem rho_one (k : Lattice (q+2)) : 1 ≤ rho q k :=
  Real.one_le_sqrt.mpr ((model q).one_le k)

theorem rho_pos (k : Lattice (q+2)) : 0 < rho q k :=
  zero_lt_one.trans_le (rho_one q k)

theorem rho_even (k : Lattice (q+2)) :
    rho q ((model q).reflect k) = rho q k := by
  simp only [rho,(model q).even]

theorem rho_sq (k : Lattice (q+2)) :
    (rho q k)^2 = ∑ i : Fin (q+2), ((Dir q i).q k)^2 := by
  rw [rho,Real.sq_sqrt (zero_le_one.trans ((model q).one_le k))]
  change (0:ℝ)+latticeEigen k = ∑ i : Fin (q+2),
    (2*Real.pi*(k.val i:ℝ))^2
  rw [zero_add,latticeEigen]
  simp_rw [mul_pow (2*Real.pi)]
  rw [← Finset.mul_sum] <;> ring

/-- The denominator of the bounded radial reconstruction symbol. -/
def den (n : ℕ) (k : Lattice (q+2)) : ℝ :=
  ∑ i : Fin (q+2), (((Dir q i).q k)^2)^(n+1)

theorem radial_le_den (n : ℕ) (k : Lattice (q+2)) :
    rho q k^(n+1) ≤ ((q+2:ℕ):ℝ)^(n+1)*den q n k := by
  have h : rho q k ≤ (rho q k)^2 := by
    nlinarith only [rho_one q k,mul_nonneg (rho_pos q k).le (sub_nonneg.mpr (rho_one q k))]
  calc
    _ ≤ ((rho q k)^2)^(n+1) := pow_le_pow_left₀ (rho_pos q k).le h _
    _ = (∑ i : Fin (q+2), ((Dir q i).q k)^2)^(n+1) := by rw [rho_sq]
    _ ≤ _ := GraphFourierOrbits.coordinateMomentBound
      (fun i : Fin (q+2) => ((Dir q i).q k)^2) (fun _ => sq_nonneg _) n

theorem den_pos (n : ℕ) (k : Lattice (q+2)) : 0 < den q n k := by
  by_contra! hn
  have h := (radial_le_den q n k).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ((q+2:ℕ):ℝ)^(n+1)) hn)
  exact (not_lt_of_ge h) (pow_pos (rho_pos q k) _)

def ratio (n : ℕ) (k : Lattice (q+2)) : ℝ :=
  rho q k^(n+1)/den q n k

theorem ratio_nonneg (n : ℕ) (k : Lattice (q+2)) : 0 ≤ ratio q n k :=
  div_nonneg (pow_nonneg (rho_pos q k).le _) (den_pos q n k).le

theorem ratio_bound (n : ℕ) (k : Lattice (q+2)) :
    ratio q n k ≤ ((q+2:ℕ):ℝ)^(n+1) :=
  (div_le_iff₀ (den_pos q n k)).mpr (radial_le_den q n k)

theorem ratio_even (n : ℕ) (k : Lattice (q+2)) :
    ratio q n ((model q).reflect k) = ratio q n k := by
  unfold ratio den
  rw [rho_even]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(Dir q i).odd,neg_sq]

/-- The symbol acts boundedly on the original unweighted Fourier
Hilbert carrier. Its bound is independent of time. -/
def radialSymbol (n : ℕ) : Symbol (model q) where
  g := ratio q n
  mem := memLp_top_of_bound (measurable_of_countable (ratio q n)).aestronglyMeasurable
    (((q+2:ℕ):ℝ)^(n+1)) (.of_forall fun k => by
      rw [Real.norm_of_nonneg (ratio_nonneg q n k)]
      exact ratio_bound q n k)
  even := ratio_even q n

/-- Even derivatives can be converted to real even multipliers by a
single sign correction. No complexification of the real datum is needed. -/
private theorem frequency_even (i : Fin (q+2)) (k : Lattice (q+2)) (j : ℕ) :
    (frequency q i k)^(2*j) =
      (((-1:ℝ)^j * (((Dir q i).q k)^2)^j : ℝ) : ℂ) := by
  have hs : (frequency q i k)^2 = ((-((Dir q i).q k)^2 : ℝ) : ℂ) := by
    unfold frequency
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [pow_mul,hs,← Complex.ofReal_pow]
  congr 1
  rw [← neg_one_mul,mul_pow]

private theorem signed_moment (i : Fin (q+2)) (k : Lattice (q+2))
    (j : ℕ) (w : Velocity (q+2)) :
    (-1:ℝ)^j • ((frequency q i k)^(2*j) • w) =
      (((Dir q i).q k)^2)^j • w := by
  rw [frequency_even,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
  rw [← Complex.ofReal_mul]
  have h : (-1:ℝ)^j*((-1:ℝ)^j*(((Dir q i).q k)^2)^j) =
      (((Dir q i).q k)^2)^j := by
    rw [← mul_assoc,← mul_pow]
    norm_num
  rw [h] <;> simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]

/-- Apply the bounded radial symbol on the ambient Fourier field. -/
private def ambientRadial (n : ℕ) : Field (model q) →L[ℝ] Field (model q) :=
  FourierProjection.scalar (model q) (radialSymbol q n)

private theorem ambientRadial_ae (n : ℕ) (w : Field (model q)) :
    ⇑(ambientRadial q n w) =ᵐ[(model q).μ]
      fun k => ratio q n k • w k := by
  let M := model q
  let s := radialSymbol q n
  have he := (ContinuousLinearMap.lsmul ℝ ℝ (E:=Velocity (q+2))).coeFn_holder
    (r:=2) (s.mem.toLp s.g) w
  filter_upwards [he,s.mem.coeFn_toLp] with k h hr
  change (ambientRadial q n w) k = _ at h
  exact h.trans (by rw [hr]; rfl)

/-- One actual nested Bochner representative for the entire radial
moment, built from finitely many global directional witnesses. -/
/-- Deterministic bounded reconstruction of a radial force from the
actual even directional derivatives. This expression is continuous
linear in each of its finitely many force inputs. -/
def radialAmbient (n : ℕ) (z : Fin (q+2) → ForceField q) : ForceField q :=
  (ambientRadial q n).compLp (∑ i : Fin (q+2), (-1:ℝ)^(n+1) • z i)

theorem radialAmbient_ae (u : Coordinate q) (n : ℕ)
    (z : Fin (q+2) → ForceField q)
    (hz : ∀ i : Fin (q+2), ∀ᵐ t ∂halfMeasure, ⇑(z i t) =ᵐ[(model q).μ] fun k =>
        (frequency q i k)^(2*(n+1)) • (u.snd t).val k) :
    ∀ᵐ t ∂halfMeasure, ⇑(radialAmbient q n z t) =ᵐ[(model q).μ] fun k =>
        rho q k^(n+1) • (u.snd t).val k := by
  let w (i : Fin (q+2)) : ForceField q := (-1:ℝ)^(n+1) • z i
  have hw (i : Fin (q+2)) :
      ∀ᵐ t ∂halfMeasure, ⇑(w i t) =ᵐ[(model q).μ] fun k =>
        (((Dir q i).q k)^2)^(n+1) • (u.snd t).val k := by
    filter_upwards [hz i,Lp.coeFn_smul ((-1:ℝ)^(n+1)) (z i)] with t ht he
    change w i t = (-1:ℝ)^(n+1) • z i t at he
    rw [he]
    filter_upwards [ht,Lp.coeFn_smul ((-1:ℝ)^(n+1)) (z i t)] with k h h'
    exact h'.trans ((congrArg (fun v : Velocity (q+2) => (-1:ℝ)^(n+1) • v) h).trans
      (signed_moment q i k (n+1) _))
  let v : ForceField q := ∑ i : Fin (q+2), w i
  have hv : ∀ᵐ t ∂halfMeasure, ⇑(v t) =ᵐ[(model q).μ] fun k =>
      den q n k • (u.snd t).val k := by
    filter_upwards [ae_all_iff.mpr hw,Lp.coeFn_fun_finsetSum Finset.univ w] with t ht hsum
    change v t = ∑ i : Fin (q+2), w i t at hsum
    rw [hsum]
    filter_upwards [ae_all_iff.mpr ht,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i => w i t)] with k hk he
    rw [he]
    simp_rw [hk]
    rw [← Finset.sum_smul] <;> rfl
  let L := ambientRadial q n
  change ∀ᵐ t ∂halfMeasure, ⇑(L.compLp v t) =ᵐ[(model q).μ] fun k =>
    rho q k^(n+1) • (u.snd t).val k
  filter_upwards [hv,L.coeFn_compLp v] with t ht hL
  rw [hL]
  filter_upwards [ambientRadial_ae q n (v t),ht] with k hk h
  rw [hk,h,smul_smul]
  change (rho q k^(n+1)/den q n k)*den q n k • (u.snd t).val k = _
  rw [div_mul_cancel₀ _ (den_pos q n k).ne']

private theorem radialAmbient_exists (u : Coordinate q) (n : ℕ)
    (directional : ∀ i : Fin (q+2), ∃ z : ForceField q,
      ∀ᵐ t ∂halfMeasure, ⇑(z t) =ᵐ[(model q).μ] fun k =>
        (frequency q i k)^(2*(n+1)) • (u.snd t).val k) :
    ∃ z : ForceField q, ∀ᵐ t ∂halfMeasure,
      ⇑(z t) =ᵐ[(model q).μ] fun k =>
        rho q k^(n+1) • (u.snd t).val k := by
  choose z hz using directional
  exact ⟨radialAmbient q n z,radialAmbient_ae q u n z hz⟩

/-- The radial representative is already real and solenoidal since its
pointwise coefficient multiplier is real and even. Projecting it into
the native closed sector leaves it exactly unchanged almost everywhere. -/
def projectRadial : ForceField q →L[ℝ] Force q :=
  (solenoidal (model q)).orthogonalProjectionOnto.compLpL 2 halfMeasure

theorem projectRadial_ae (u : Coordinate q) (j : ℕ)
    (z : ForceField q)
    (hz : ∀ᵐ t ∂halfMeasure, ⇑(z t) =ᵐ[(model q).μ]
      fun k => rho q k^j • (u.snd t).val k) :
    ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (projectRadial q z t).val k = rho q k^j • (u.snd t).val k := by
  let M := model q
  let P := (solenoidal M).orthogonalProjectionOnto
  change ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
    ((P.compLp z) t).val k = rho q k^j • (u.snd t).val k
  filter_upwards [hz,P.coeFn_compLp z] with t ht hP
  have hmem : z t ∈ solenoidal M := by
    change FourierTrace.admissible M (z t)
    have hsol : FourierTrace.admissible M (u.snd t).val := (u.snd t).property
    filter_upwards [ht,M.reflect_ae ht,hsol] with k hk hr hs
    constructor
    · intro i
      rw [hk,hr,rho_even]
      simp [PiLp.smul_apply,Complex.real_smul,hs.1 i]
    · rw [hk]
      simp only [PiLp.smul_apply,Complex.real_smul]
      simp_rw [mul_left_comm (↑(M.coord k _) : ℂ) (↑(rho q k^j) : ℂ),
        ← Finset.mul_sum,hs.2,mul_zero]
  have hfix : P (z t) = (⟨z t,hmem⟩ : V q) :=
    (solenoidal M).orthogonalProjectionOnto_mem_subspace_eq_self ⟨z t,hmem⟩
  intro k
  rw [show (P.compLp z) t = P (z t) from hP,hfix]
  exact Measure.ae_count_iff.mp ht k

private theorem project_radial (u : Coordinate q) (j : ℕ)
    (z : ForceField q)
    (hz : ∀ᵐ t ∂halfMeasure, ⇑(z t) =ᵐ[(model q).μ]
      fun k => rho q k^j • (u.snd t).val k) :
    ∃ f : Force q, ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (f t).val k = rho q k^j • (u.snd t).val k :=
  ⟨projectRadial q z,projectRadial_ae q u j z hz⟩

def radialCombine (n : ℕ) (z : Fin (q+2) → ForceField q) : Force q :=
  projectRadial q (radialAmbient q n z)

theorem radialCombine_ae (u : Coordinate q) (n : ℕ)
    (z : Fin (q+2) → ForceField q)
    (hz : ∀ i : Fin (q+2), ∀ᵐ t ∂halfMeasure, ⇑(z i t) =ᵐ[(model q).μ] fun k =>
        (frequency q i k)^(2*(n+1)) • (u.snd t).val k) :
    ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (radialCombine q n z t).val k = rho q k^(n+1) • (u.snd t).val k :=
  projectRadial_ae q u (n+1) (radialAmbient q n z) (radialAmbient_ae q u n z hz)

theorem radialCombine_smooth (n : ℕ) :
    ContDiff ℝ ∞ (radialCombine q n) := by
  unfold radialCombine radialAmbient
  apply (projectRadial q).contDiff.comp
  apply ((ambientRadial q n).compLpL 2 halfMeasure).contDiff.comp
  apply ContDiff.sum
  intro i _
  exact ((ContinuousLinearMap.proj i : (Fin (q+2) → ForceField q) →L[ℝ] ForceField q).contDiff).const_smul _

theorem radialForce_exists (u : Coordinate q)
    (moments : ∀ (i : Fin (q+2)) (m : ℕ), ∃ z : ForceField q,
      ∀ᵐ t ∂halfMeasure, ⇑(z t) =ᵐ[(model q).μ] fun k =>
        (frequency q i k)^m • (u.snd t).val k) (j : ℕ) :
    ∃ f : Force q, ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (f t).val k = rho q k^j • (u.snd t).val k := by
  cases j with
  | zero =>
    exact ⟨u.snd,.of_forall fun t k => by simp⟩
  | succ n =>
    obtain ⟨z,hz⟩ := radialAmbient_exists q u n (fun i => moments i (2*(n+1)))
    exact project_radial q u (n+1) z hz

/-- The existing global inverse gives all higher normalized-force
coordinates of the exact admitted solution. -/
theorem GGH_PERIODIC_RADIAL_FORCE_MOMENTS {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (u : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) u =
      O4PeriodicGraph.heat q (a.val 0)) (j : ℕ) :
    ∃ f : Force q, ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (f t).val k = rho q k^j • (u.snd t).val k :=
  radialForce_exists q u
    (fun i m => GGH_PERIODIC_GLOBAL_FORCE_MOMENTS q hν a u hit i m) j

def forceDown : Force q →L[ℝ] Force q :=
  (J (model q)).compLpL 2 halfMeasure

theorem forceDown_injective : Function.Injective (forceDown q) := by
  intro f g h
  apply Lp.ext
  filter_upwards [(J (model q)).coeFn_compLp f,
    (J (model q)).coeFn_compLp g] with t hf hg
  apply StokesCausality.injective_embedding (model q)
  have he := congrArg (fun w : Force q => w t) h
  change (J (model q)).compLp f t = (J (model q)).compLp g t at he
  rwa [hf,hg] at he

/-- The native lowering map is applied to both normalized graph
coordinates. The force order is always the trace order minus one. -/
def pathDown (_j : ℕ) : Coordinate q →L[ℝ] Coordinate q :=
  (O4PeriodicAtlas.coordinates q).symm.toContinuousLinearMap.comp
    ((((J (model q)).comp (ContinuousLinearMap.fst ℝ (V q) (Force q))).prod
      ((forceDown q).comp (ContinuousLinearMap.snd ℝ (V q) (Force q)))).comp
      (O4PeriodicAtlas.coordinates q).toContinuousLinearMap)

theorem pathDown_injective (j : ℕ) : Function.Injective (pathDown q j) := by
  intro x y h
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact StokesCausality.injective_embedding (model q)
      (congrArg (fun z : Coordinate q => z.fst) h)
  · exact forceDown_injective q (congrArg (fun z : Coordinate q => z.snd) h)

abbrev PathTower := FrechetTower.coherent (E:=fun _ => Coordinate q) (pathDown q)

theorem pathTower_complete : CompleteSpace (PathTower q) := inferInstance

theorem pathTower_base_injective :
    Function.Injective (FrechetTower.ev (pathDown q) 0) := by
  intro x y h
  apply Subtype.ext
  funext j
  induction j with
  | zero => exact h
  | succ j ih =>
    apply pathDown_injective q j
    rw [x.property j,y.property j]
    exact ih

private theorem forceLevel_unique (u : Coordinate q) (j : ℕ) {f g : Force q}
    (hf : ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (f t).val k = rho q k^j • (u.snd t).val k)
    (hg : ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (g t).val k = rho q k^j • (u.snd t).val k) : f=g := by
  apply Lp.ext
  filter_upwards [hf,hg] with t h1 h2
  apply Subtype.ext
  apply Lp.ext
  exact .of_forall fun k => (h1 k).trans (h2 k).symm

private theorem forceLevel_down (u : Coordinate q) (j : ℕ) {f g : Force q}
    (hf : ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (f t).val k = rho q k^(j+1) • (u.snd t).val k)
    (hg : ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (g t).val k = rho q k^j • (u.snd t).val k) :
    forceDown q f = g := by
  apply forceLevel_unique q u j _ hg
  filter_upwards [hf,(J (model q)).coeFn_compLp f] with t h h'
  intro k
  change (forceDown q f t).val k = _
  rw [show forceDown q f t = J (model q) (f t) from h']
  have he := Measure.ae_count_iff.mp
    (multiplier_ae (model q) (lower (model q)) (f t)) k
  change (J (model q) (f t)).val k = (rho q k)⁻¹ • (f t).val k at he
  rw [he,h k,smul_smul,pow_succ]
  congr 1 <;> (field_simp [(rho_pos q k).ne'] <;> ring)

/-- Build the unique compatible all-order trajectory from the exact
critical hit, with its original physical smooth trace at every level. -/
theorem GGH_PERIODIC_GLOBAL_TRAJECTORY_TOWER {ν : ℝ} (hν : 0 < ν)
    (a : DataTower q) (u : Coordinate q)
    (hit : criticalDuhamelGraph (O4PeriodicGraph.product q hν) u =
      O4PeriodicGraph.heat q (a.val 0)) :
    ∃! x : PathTower q, x.val 0 = u ∧
      (∀ j, (x.val j).fst = a.val j) ∧
      ∀ j, ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
        ((x.val j).snd t).val k = rho q k^j • (u.snd t).val k := by
  choose f hf using GGH_PERIODIC_RADIAL_FORCE_MOMENTS q hν a u hit
  let x : PathTower q := ⟨fun j => WithLp.toLp 2 (a.val j,f j),by
    intro j
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact a.property j
    · exact forceLevel_down q u j (hf (j+1)) (hf j)⟩
  have ha : a.val 0 ∈ O4PeriodicAtlas.admitted q hν :=
    (O4PeriodicAtlas.admitted_iff q hν _).mpr ⟨u,hit⟩
  have hu : O4PeriodicAtlas.chart q hν (a.val 0) = u :=
    O4PeriodicGraph.graph_injective q hν
      ((O4PeriodicAtlas.chart_hit q hν ha).trans hit.symm)
  have ht := O4PeriodicAtlas.chart_trace q hν ha
  rw [hu] at ht
  have h0 : x.val 0 = u := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact ht.symm
    · exact forceLevel_unique q u 0 (hf 0) (.of_forall fun t k => by simp)
  refine ⟨x,⟨h0,fun _ => rfl,hf⟩,?_⟩
  intro y hy
  exact pathTower_base_injective q (hy.1.trans h0.symm)

/-- Only admitted data are lifted. The returned tower is the same
selected critical graph solution, with no nonlinear coverage premise. -/
def chartTower {ν : ℝ} (hν : 0 < ν) (a : DataTower q)
    (ha : a.val 0 ∈ O4PeriodicAtlas.admitted q hν) : PathTower q :=
  (GGH_PERIODIC_GLOBAL_TRAJECTORY_TOWER q hν a _
    (O4PeriodicAtlas.chart_hit q hν ha)).choose

theorem chartTower_base {ν : ℝ} (hν : 0 < ν) (a : DataTower q)
    (ha : a.val 0 ∈ O4PeriodicAtlas.admitted q hν) :
    (chartTower q hν a ha).val 0 = O4PeriodicAtlas.chart q hν (a.val 0) :=
  (GGH_PERIODIC_GLOBAL_TRAJECTORY_TOWER q hν a _
    (O4PeriodicAtlas.chart_hit q hν ha)).choose_spec.1.1

theorem chartTower_trace {ν : ℝ} (hν : 0 < ν) (a : DataTower q)
    (ha : a.val 0 ∈ O4PeriodicAtlas.admitted q hν) (j : ℕ) :
    ((chartTower q hν a ha).val j).fst = a.val j :=
  (GGH_PERIODIC_GLOBAL_TRAJECTORY_TOWER q hν a _
    (O4PeriodicAtlas.chart_hit q hν ha)).choose_spec.1.2.1 j

/-- The actual Stokes trace on the coherent trajectory tower is the
continuous linear map obtained from the original trace at each level. -/
def towerTrace : PathTower q →L[ℝ] DataTower q :=
  ((ContinuousLinearMap.pi fun j =>
    (O4PeriodicGraph.trace q).comp (FrechetTower.ev (pathDown q) j))).codRestrict
      (FrechetTower.coherent (E:=fun _ => V q) (down q)) (fun x j => by
        change J (model q) ((x.val (j+1)).fst) = (x.val j).fst
        exact congrArg (fun z : Coordinate q => z.fst) (x.property j))

theorem towerTrace_chart {ν : ℝ} (hν : 0 < ν) (a : DataTower q)
    (ha : a.val 0 ∈ O4PeriodicAtlas.admitted q hν) :
    towerTrace q (chartTower q hν a ha) = a := by
  apply Subtype.ext
  funext j
  exact chartTower_trace q hν a ha j

theorem chartTower_force {ν : ℝ} (hν : 0 < ν) (a : DataTower q)
    (ha : a.val 0 ∈ O4PeriodicAtlas.admitted q hν) (j : ℕ) :
    ∀ᵐ t ∂halfMeasure, ∀ k : Lattice (q+2),
      (((chartTower q hν a ha).val j).snd t).val k =
        rho q k^j • ((O4PeriodicAtlas.chart q hν (a.val 0)).snd t).val k :=
  (GGH_PERIODIC_GLOBAL_TRAJECTORY_TOWER q hν a _
    (O4PeriodicAtlas.chart_hit q hν ha)).choose_spec.1.2.2 j

/-- Open admission domain in the original cofinal smooth datum tower.
No assertion is made that it exhausts that tower. -/
def domain {ν : ℝ} (hν : 0 < ν) : Set (DataTower q) :=
  FrechetTower.ev (down q) 0 ⁻¹' O4PeriodicAtlas.admitted q hν

theorem domain_open {ν : ℝ} (hν : 0 < ν) : IsOpen (domain q hν) :=
  (O4PeriodicAtlas.open_admitted q hν).preimage (FrechetTower.ev (down q) 0).continuous

def solutionTower {ν : ℝ} (hν : 0 < ν) (a : DataTower q) : PathTower q :=
  if ha : a ∈ domain q hν then chartTower q hν a ha else 0

theorem solutionTower_trace {ν : ℝ} (hν : 0 < ν) (a : DataTower q)
    (ha : a ∈ domain q hν) : towerTrace q (solutionTower q hν a) = a := by
  rw [solutionTower,dif_pos ha]
  exact towerTrace_chart q hν a ha

theorem solutionTower_injOn {ν : ℝ} (hν : 0 < ν) :
    InjOn (solutionTower q hν) (domain q hν) := by
  intro a ha b hb he
  exact (solutionTower_trace q hν a ha).symm.trans
    ((congrArg (towerTrace q) he).trans (solutionTower_trace q hν b hb))

#check @radialCombine_ae
#check @radialCombine_smooth
#check @GGH_PERIODIC_RADIAL_FORCE_MOMENTS
#check @GGH_PERIODIC_GLOBAL_TRAJECTORY_TOWER
#check @chartTower_base
#check @chartTower_trace
#check @chartTower_force
#check @towerTrace_chart
#check @domain_open
#check @solutionTower_injOn

end
end AttackOnStokes.Bridges.O4PeriodicTrajectoryTower
