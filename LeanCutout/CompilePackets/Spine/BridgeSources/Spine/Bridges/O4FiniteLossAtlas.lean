import Spine.Bridges.O4PeriodicTrajectoryTower
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! # O4: finite-loss smooth atlas on the native projective limit

A higher graph coordinate may depend smoothly on a higher datum norm
than its own index. Requiring identical indices would introduce an
unnecessary high-order inverse obligation. The receiving theorem below
generalizes the registered Bastiani construction to arbitrary fixed
finite losses at each output level.

The parameter-jet theorem reduces derivatives of a smooth critical
chart composed with a finite-regularity curve of bounded operators to
a finite polynomial in the chart's Banach derivatives and the operator
jets. This uses the native Faa di Bruno formula, not a separate
higher-order inverse hypothesis.

The final receiving theorem requires the actual finite-loss coordinate
calibration. It does NOT assert that calibration or O4 closure.
Source candidate only; no native compiler receipt.
-/
namespace AttackOnStokes.Bridges.O4FiniteLossAtlas

open Filter Set FrechetTower
open scoped Topology ContDiff Classical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

section Tower
variable {E Y : ℕ → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]

/-- Each output seminorm may use its own higher input Hilbert level.
Every iterated directional derivative is still taken in the actual
coherent projective limit, with joint continuity of base and directions. -/
theorem bastianiOfLossLevels (p : ∀ j, E (j+1) →L[ℝ] E j) (q : ∀ j, Y (j+1) →L[ℝ] Y j)
    (f : coherent p → coherent q) (U : Set (coherent p)) (op : IsOpen U)
    (loss : ℕ → ℕ) (level : ∀ j, E (loss j) → Y j)
    (cal : ∀ a ∈ U, ∀ j, (f a).1 j = level j (a.1 (loss j)))
    (smooth : ∀ a ∈ U, ∀ j, ContDiffAt ℝ ∞ (level j) (a.1 (loss j))) : BastianiOn f U := by
  let D := fun (n : ℕ) (a : coherent p) (h : Fin n → coherent p) (j : ℕ) =>
    iteratedFDeriv ℝ n (level j) (a.1 (loss j)) (fun i => (h i).1 (loss j))
  have lim (n) (a : coherent p) (ha : a ∈ U) (h : Fin (n+1) → coherent p) :
      Tendsto (fun t : ℝ => t⁻¹ • (D n (a+t • h 0) (Fin.tail h) - D n a (Fin.tail h)))
        (𝓝[≠] 0) (𝓝 (D (n+1) a h)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    let l := fun x => iteratedFDeriv ℝ n (level j) x (fun i => (Fin.tail h i).1 (loss j))
    have hd := (smooth a ha j).differentiableAt_iteratedFDeriv (m := n) (by exact_mod_cast ENat.natCast_lt_top n)
    have hd' : DifferentiableAt ℝ l (a.1 (loss j)) := by
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E (loss j)) (Y j) (fun i => (Fin.tail h i).1 (loss j))).differentiableAt.comp _ hd)
    have hh := hd'.hasFDerivAt.hasLineDerivAt (v := (h 0).1 (loss j))
    have ht := hh.tendsto_slope_zero
    change Tendsto (fun t : ℝ => t⁻¹ • (l (a.1 (loss j)+t • (h 0).1 (loss j)) - l (a.1 (loss j)))) _ _
    rw [show D (n+1) a h j = fderiv ℝ l (a.1 (loss j)) ((h 0).1 (loss j)) from hd.iteratedFDeriv_succ_apply_left']
    exact ht
  have stay (a : coherent p) (ha : a ∈ U) (v : coherent p) : ∀ᶠ t : ℝ in 𝓝[≠] 0, a+t • v ∈ U := by
    have hc : Continuous (fun t : ℝ => a+t • v) := by fun_prop
    exact (hc.continuousAt.eventually (op.mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
  have mem (n : ℕ) (a : coherent p) (ha : a ∈ U) (h : Fin n → coherent p) : D n a h ∈ coherent q := by
    induction n generalizing a with
    | zero =>
      have eq : D 0 a h = (f a).1 := funext (fun j => (cal a ha j).symm)
      rw [eq]; exact (f a).2
    | succ n ih =>
      apply (closed q).mem_of_tendsto (lim n a ha h)
      filter_upwards [stay a ha (h 0)] with t ht
      exact (coherent q).smul_mem _ ((coherent q).sub_mem (ih _ ht _) (ih _ ha _))
  let J := fun n a h => if ha : a ∈ U then (⟨D n a h,mem n a ha h⟩ : coherent q) else 0
  have spec (n) (a : coherent p) (ha : a ∈ U) (h) : (J n a h).1 = D n a h := by simp [J,ha]
  refine ⟨J,?_,?_,?_⟩
  · intro a ha h; apply Subtype.ext; rw [spec _ _ ha]; exact funext fun j => (cal _ ha j).symm
  · intro n z hz
    apply tendsto_subtype_rng.mpr
    apply continuousWithinAt_pi.mpr
    intro j
    have h1 := (smooth z.1 hz.1 j).continuousAt_iteratedFDeriv (k := n) (by exact_mod_cast (le_top (a := (n : ℕ∞))))
    have h2 : Continuous (fun h : Fin n → coherent p => fun i => (h i).1 (loss j)) := continuous_pi fun i => (ev p (loss j)).continuous.comp (continuous_apply i)
    have h3 := h1.comp ((ev p (loss j)).continuous.comp continuous_fst).continuousAt
    have hc : ContinuousAt (fun w : coherent p × (Fin n → coherent p) => D n w.1 w.2 j) z :=
      h3.eval ((h2.comp continuous_snd).continuousAt)
    exact hc.continuousWithinAt.congr (fun w hw => congrFun (spec _ _ hw.1 _) _) (congrFun (spec _ _ hz.1 _) _)
  · intro n a ha h
    apply tendsto_subtype_rng.mpr
    rw [spec _ _ ha]
    apply (lim n a ha h).congr'
    filter_upwards [stay a ha (h 0)] with t ht
    change _ = t⁻¹ • ((J n (a+t • h 0) (Fin.tail h)).1 - (J n a (Fin.tail h)).1)
    rw [spec _ _ ht,spec _ _ ha]


/-- Exact homeomorphism onto every admitted section of a finite-loss
smooth chart, using its literal continuous trace as inverse. -/
def sectionEquivOfLossLevels
    (p : ∀ j, E (j+1) →L[ℝ] E j) (r : ∀ j, Y (j+1) →L[ℝ] Y j)
    (f : coherent p → coherent r) (tr : coherent r →L[ℝ] coherent p)
    (U s : Set (coherent p)) (hs : s ⊆ U)
    (loss : ℕ → ℕ) (level : ∀ j, E (loss j) → Y j)
    (cal : ∀ a ∈ U, ∀ j, (f a).1 j = level j (a.1 (loss j)))
    (smooth : ∀ a ∈ U, ∀ j, ContDiffAt ℝ ∞ (level j) (a.1 (loss j)))
    (left : ∀ a ∈ U, tr (f a) = a) : s ≃ₜ (f '' s) := by
  apply DimensionalGGHMMSM.imageHomeomorph f tr s _ tr.continuous
    (fun a ha => left a (hs ha))
  intro a ha
  apply tendsto_subtype_rng.mpr
  apply continuousWithinAt_pi.mpr
  intro j
  have H := ((smooth a (hs ha) j).continuousAt.comp
    (ev p (loss j)).continuous.continuousAt).continuousWithinAt
  exact H.congr (fun b hb => (cal b (hs hb) j).symm)
    (cal a (hs ha) j).symm

end Tower

section ParameterJet
variable {A B X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At fixed translation order, all the operator derivatives at zero
are fixed bounded linear maps. The resulting parameter polynomial is
smooth wherever the original Banach chart is smooth. -/
def jetPolynomial (P : ℝ → A →L[ℝ] B) (U : B → X) (m : ℕ) (a : A) : X :=
  ∑ c : OrderedFinpartition m,
    iteratedFDeriv ℝ c.length U (P 0 a)
      (fun i => (iteratedDeriv (c.partSize i) P 0) a)

theorem jetPolynomial_eq (P : ℝ → A →L[ℝ] B) (U : B → X)
    (m : ℕ) (a : A) (hP : ContDiffAt ℝ m P 0)
    (hU : ContDiffAt ℝ m U (P 0 a)) :
    iteratedDeriv m (fun h => U (P h a)) 0 = jetPolynomial P U m a := by
  let L := ContinuousLinearMap.apply ℝ B a
  have hC : ContDiffAt ℝ m (fun h => P h a) 0 :=
    L.contDiff.contDiffAt.comp 0 hP
  have h : ContDiffAt ℝ m U ((fun h => P h a) 0) :=
    hU
  have eq := iteratedFDeriv_comp h hC (i:=m) le_rfl
  rw [iteratedDeriv_eq_iteratedFDeriv,
    show (fun h => U (P h a)) = U ∘ (fun h => P h a) from rfl,eq]
  simp only [FormalMultilinearSeries.taylorComp,
    ContinuousMultilinearMap.sum_apply,FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition,ftaylorSeries,Function.comp_def,jetPolynomial]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  funext i
  have e := L.iteratedFDeriv_comp_left hP
    (i:=c.partSize i) (by exact_mod_cast c.partSize_le i)
  change iteratedFDeriv ℝ (c.partSize i) (fun h => P h a) 0 =
    L.compContinuousMultilinearMap (iteratedFDeriv ℝ (c.partSize i) P 0) at e
  rw [e]
  rfl

theorem jetPolynomial_smooth (P : ℝ → A →L[ℝ] B) (U : B → X)
    (m : ℕ) (a : A) (hU : ContDiffAt ℝ ∞ U (P 0 a)) :
    ContDiffAt ℝ ∞ (jetPolynomial P U m) a := by
  unfold jetPolynomial
  apply ContDiffAt.sum
  intro c _
  have hu : ContDiffAt ℝ ∞
      (fun b => iteratedFDeriv ℝ c.length U (P 0 b)) a :=
    (hU.iteratedFDeriv_right (m:=∞) (i:=c.length) (by simp)).comp
      a (P 0).contDiff.contDiffAt
  have hv : ContDiffAt ℝ ∞
      (fun b : A => fun i : Fin c.length => (iteratedDeriv (c.partSize i) P 0) b) a :=
    contDiffAt_pi.mpr (fun i => (iteratedDeriv (c.partSize i) P 0).contDiff.contDiffAt)
  fun_prop

/-- A fixed finite translation jet has all parameter derivatives.
It does not require the operator curve to be smooth to infinite order
in the operator norm, which would fail at fixed Sobolev loss. -/
theorem parameterJet_smooth (P : ℝ → A →L[ℝ] B) (U : B → X)
    (m : ℕ) (a : A) (hP : ContDiffAt ℝ m P 0)
    (hU : ContDiffAt ℝ ∞ U (P 0 a)) :
    ContDiffAt ℝ ∞ (fun b => iteratedDeriv m (fun h => U (P h b)) 0) a := by
  apply (jetPolynomial_smooth P U m a hU).congr_of_eventuallyEq
  have hm : ContDiffAt ℝ m U (P 0 a) :=
    hU.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
  have near := (P 0).continuous.continuousAt.tendsto.eventually
    (hm.eventually (by simp))
  filter_upwards [near] with b hb
  exact jetPolynomial_eq P U m b hP hb

end ParameterJet

open O4PeriodicHalfLine O4PeriodicDataTower O4PeriodicTrajectoryTower

/-- Native receiving endpoint: once each actual radial trajectory
coordinate is identified with a smooth finite-loss map, the full
Bastiani atlas and exact section isomorphisms follow in the original
coherent topology. The finite-loss physical calibration is explicit. -/
theorem GGH_PERIODIC_BASTIANI_OF_FINITE_LOSS (q : ℕ) {ν : ℝ} (hν : 0 < ν)
    (loss : ℕ → ℕ) (level : ℕ → V q → Coordinate q)
    (cal : ∀ a ∈ domain q hν, ∀ j,
      (solutionTower q hν a).val j = level j (a.val (loss j)))
    (smooth : ∀ a ∈ domain q hν, ∀ j,
      ContDiffAt ℝ ∞ (level j) (a.val (loss j))) :
    BastianiOn (solutionTower q hν) (domain q hν) ∧
      ∀ s : Set (DataTower q), s ⊆ domain q hν →
        Nonempty (s ≃ₜ (solutionTower q hν '' s)) := by
  refine ⟨bastianiOfLossLevels (down q) (pathDown q) (solutionTower q hν)
    (domain q hν) (domain_open q hν) loss level cal smooth,?_⟩
  intro s hs
  exact ⟨sectionEquivOfLossLevels (down q) (pathDown q) (solutionTower q hν)
    (towerTrace q) (domain q hν) s hs loss level cal smooth
      (solutionTower_trace q hν)⟩

#check @bastianiOfLossLevels
#check @jetPolynomial_eq
#check @parameterJet_smooth
#check @GGH_PERIODIC_BASTIANI_OF_FINITE_LOSS

end
end AttackOnStokes.Bridges.O4FiniteLossAtlas
