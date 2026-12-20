import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePrimeTail
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Trace
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeTwist
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.Finite

/-!
# WX-01. Euler comparisons at low prime powers

Continue a multiplicative identity from the half-plane of absolute
convergence through one regular boundary point. The exponential of the
difference series never vanishes. The comparison also permits auxiliary
factors on the source side, without dividing by any of their strip values.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH
open LanglandsAssembly.PoissonLelongTopLevel
open scoped Topology

/-- A common boundary point suffices for the identity principle. -/
theorem through_boundary {f g : ℂ → ℂ} {x : ℝ} (hx : x < 1)
    (hf : ∀ s : ℂ, x < s.re → s.re < 1 → AnalyticAt ℂ f s)
    (hg : ∀ s : ℂ, x < s.re → s.re < 1 → AnalyticAt ℂ g s)
    {w : ℂ} (hw : w.re = 1) (af : AnalyticAt ℂ f w) (ag : AnalyticAt ℂ g w)
    (he : ∀ z : ℂ, 1 < z.re → f z = g z)
    {s : ℂ} (hs : x < s.re) (hs' : s.re < 1) : f s = g s := by
  let V := {z : ℂ | x < z.re} ∩ {z : ℂ | z.re < 1}
  have hv : IsPreconnected V :=
    ((convex_halfSpace_re_gt x).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hp : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hleft : w ∈ closure V := by
    have hl : Tendsto (fun r : ℝ => w - r) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      simpa using ht.const_sub w
    refine mem_closure_of_tendsto hl ?_
    have hb : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < 1 - x :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx))
    filter_upwards [hp, hb] with r hr hxr
    change x < (w - (r : ℂ)).re ∧ (w - (r : ℂ)).re < 1
    rw [Complex.sub_re, Complex.ofReal_re, hw]
    constructor <;> linarith
  have hright : w ∈ closure ({z | f z = g z} \ {w}) := by
    have hr : Tendsto (fun r : ℝ => w + r) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      simpa using ht.const_add w
    refine mem_closure_of_tendsto hr ?_
    filter_upwards [hp] with r hr'
    have hgt : 1 < (w + (r : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re, hw]
      exact lt_add_of_pos_right _ hr'
    refine ⟨he _ hgt, ?_⟩
    change w + (r : ℂ) ≠ w
    exact fun h => (ne_of_gt hgt) ((congrArg Complex.re h).trans hw)
  have hc : IsPreconnected (insert w V) :=
    hv.subset_closure (Set.subset_insert _ _) (Set.insert_subset hleft subset_closure)
  have hf' : AnalyticOnNhd ℂ f (insert w V) := by
    rintro z (rfl | hz)
    · exact af
    · exact hf z hz.1 hz.2
  have hg' : AnalyticOnNhd ℂ g (insert w V) := by
    rintro z (rfl | hz)
    · exact ag
    · exact hg z hz.1 hz.2
  exact hf'.eqOn_of_preconnected_of_mem_closure hg' hc (Set.mem_insert _ _) hright
    (Set.mem_insert_of_mem _ ⟨hs, hs'⟩)

/-- The boundary condition provides a common regular height for any
finite list. It permits finitely many distinct translated poles. -/
structure EulerBranch where
  value : ℂ → ℂ
  coeff : ℕ → ℂ
  expansion : WX03.EulerLog coeff value
  strip : ∀ s, InCriticalStrip s → AnalyticAt ℂ value s
  edge : ∀ᶠ t : ℝ in atTop, AnalyticAt ℂ value (Complex.mk 1 t)

namespace EulerBranch

def unit : EulerBranch where
  value := fun _ => 1
  coeff := 0
  expansion := ⟨rfl, fun _ _ => ⟨LSeriesSummable_zero, by simp [LSeries_zero]⟩⟩
  strip := fun _ _ => analyticAt_const
  edge := Eventually.of_forall fun _ => analyticAt_const

def mul (U V : EulerBranch) : EulerBranch where
  value := fun s => U.value s * V.value s
  coeff := U.coeff + V.coeff
  expansion := U.expansion.mul V.expansion
  strip := fun s hs => (U.strip s hs).mul (V.strip s hs)
  edge := (U.edge.and V.edge).mono fun _ ht => ht.1.mul ht.2

def prod {n : ℕ} (T : Fin n → EulerBranch) : EulerBranch where
  value := fun s => ∏ i, (T i).value s
  coeff := ∑ i, (T i).coeff
  expansion := WX03.EulerLog.prod (u := fun i => (T i).coeff) (v := fun i => (T i).value)
    (fun i => (T i).expansion)
  strip := fun s hs => Finset.analyticAt_fun_prod (f := fun i => (T i).value)
    Finset.univ fun i _ => (T i).strip s hs
  edge := by
    have he : ∀ᶠ t : ℝ in atTop, ∀ i, AnalyticAt ℂ (T i).value (Complex.mk 1 t) :=
      eventually_all.mpr fun i => (T i).edge
    exact he.mono fun _ ht => Finset.analyticAt_fun_prod (f := fun i => (T i).value)
      Finset.univ fun i _ => ht i

/-- The factor on the right is a unit throughout the comparison strip.
No logarithm of a value at a zero is taken. -/
theorem compare (U V : EulerBranch) {d : ℕ} (h : PrimeMatch U.coeff V.coeff d)
    {s : ℂ} (hs : InCriticalStrip s) (hd : 0 < d) (hx : 1 / (d : ℝ) < s.re) :
    U.value s = V.value s * Complex.exp (LSeries (U.coeff - V.coeff) s) := by
  let R := fun z => Complex.exp (LSeries (U.coeff - V.coeff) z)
  have hr (z : ℂ) (hz : 1 / (d : ℝ) < z.re) : AnalyticAt ℂ R z :=
    (h.analytic hd hz).cexp'
  have he (z : ℂ) (hz : 1 < z.re) : U.value z = (V.value * R) z := by
    obtain ⟨ha, hua⟩ := U.expansion.right z hz
    obtain ⟨hb, hvb⟩ := V.expansion.right z hz
    change U.value z = V.value z * Complex.exp (LSeries (U.coeff - V.coeff) z)
    rw [hua, hvb, LSeries_sub ha hb, ← Complex.exp_add, add_comm, sub_add_cancel]
  obtain ⟨t, hu, hv⟩ := (U.edge.and V.edge).exists
  have h1 := hx.trans hs.2
  have h0 : 0 ≤ 1 / (d : ℝ) := by positivity
  exact through_boundary (f := U.value) (g := V.value * R) h1
    (fun z hz hz' => U.strip z ⟨h0.trans_lt hz, hz'⟩)
    (fun z hz hz' => (V.strip z ⟨h0.trans_lt hz, hz'⟩).mul (hr z hz))
    (w := Complex.mk 1 t) rfl hu (hv.mul (hr (Complex.mk 1 t) h1)) he hx hs.2

theorem zero_iff (U V : EulerBranch) {d : ℕ} (h : PrimeMatch U.coeff V.coeff d)
    {s : ℂ} (hs : InCriticalStrip s) (hd : 0 < d) (hx : 1 / (d : ℝ) < s.re) :
    U.value s = 0 ↔ V.value s = 0 := by
  rw [U.compare V h hs hd hx, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

end EulerBranch

/-- Each standard factor on the target side must produce a mark at its
actual zero. There is no condition on Grand data outside this list. -/
structure GrandEulerList (F : LanglandsFamily) where
  count : ℕ
  datum : Fin count → F.Datum
  term : Fin count → EulerBranch
  mark : ∀ i s, InCriticalStrip s → (term i).value s = 0 → F.nontrivialZero (datum i) s

variable {F : LanglandsFamily}

def GrandEulerList.ofAdapter (G : GlobalPLSIAdapter F.nontrivialZero)
    {n : ℕ} (g : Fin n → F.Datum) (T : Fin n → EulerBranch)
    (link : ∀ i s, InCriticalStrip s → ∃ u : ℂ,
      (G.data (g i)).F (PoissonLelong.center s) = u * (T i).value s) : GrandEulerList F where
  count := n
  datum := g
  term := T
  mark := by
    intro i s hs hz
    obtain ⟨u, hu⟩ := link i s hs
    rw [hz, mul_zero] at hu
    obtain ⟨w, hw, he⟩ := G.no_extra_zeros (g i) _ hu
    have hsw : s = w := by
      apply Complex.ext
      · have hr : s.re - 1/2 = w.re - 1/2 := congrArg Complex.re he
        linarith
      · simpa [PoissonLelong.center] using congrArg Complex.im he
    exact hsw.symm ▸ hw

/-- An auxiliary product moves negative terms in a logarithm comparison
to the source side. It needs no Grand label. Use EulerBranch.unit if absent. -/
structure EulerLift (F : LanglandsFamily) (f : ℂ → ℂ) (d : ℕ) where
  source : EulerBranch
  omissions : OmitsFactors f source.value
  aux : EulerBranch
  targets : GrandEulerList F
  matchP : PrimeMatch (source.mul aux).coeff (EulerBranch.prod targets.term).coeff d

theorem EulerLift.transfer {f : ℂ → ℂ} {d : ℕ} (M : EulerLift F f d)
    {s : ℂ} (hs : InCriticalStrip s) (hz : f s = 0) (hd : 0 < d)
    (hx : 1 / (d : ℝ) < s.re) : ∃ g, F.nontrivialZero g s := by
  have he := (M.source.mul M.aux).zero_iff (EulerBranch.prod M.targets.term) M.matchP hs hd hx
  have hv := (M.omissions.zero_iff hs).mp hz
  have ht : (∏ i, (M.targets.term i).value s) = 0 :=
    he.mp (mul_eq_zero_of_left hv (M.aux.value s))
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ht
  exact ⟨M.targets.datum i, M.targets.mark i s hs hi⟩

#print axioms through_boundary
#print axioms EulerBranch.compare
#print axioms EulerBranch.zero_iff
#print axioms GrandEulerList.ofAdapter
#print axioms EulerLift.transfer

end Secondgen.Admission.OddURH.WX01

end
