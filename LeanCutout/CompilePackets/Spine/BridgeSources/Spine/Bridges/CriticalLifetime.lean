import Spine.Bridges.CriticalExtension
import Spine.Bridges.CriticalRestriction
import Spine.Bridges.CriticalUniqueness

namespace AttackOnStokes.Bridges.CriticalLifetime
open MeasureTheory Set FourierTrace StokesSpectrum CriticalEndpoint
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 450000
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)
variable (B : H M →L[ℝ] H M →L[ℝ] H M) {ν : ℝ} (hν : 0 < ν)

/-- Native graph embeddings on each positive finite horizon. -/
def Embeddings := ∀ S, ∀ hS : 0 < S, ∃ c, GraphData.Bounded M b hS hν c ∧ 0 ≤ c

variable (a : H M)

/-- Existence on the closed slab with its physical projected equation. -/
def Reaches (S : ℝ) := ∃ hS : 0 < S, ∃ x : Slab M S, x.1.1 = a ∧ solves M b (-B) hS hν x

private theorem restrict_solution {S R : ℝ} (hS : 0 < S) (hR : 0 < R) (le : S ≤ R)
    (x : Slab M R) (hx : solves M b (-B) hR hν x) :
    solves M b (-B) hS hν (CriticalLocal.restrictPath le (J M) x hR hS) :=
  (solves_iff M b (-B) hS hν _).mpr
    (CriticalLocal.restrict_satisfies (J M) (fieldEquation M b (-B) ν) le hR hS x ((solves_iff _ _ _ _ _ _).mp hx))

/-- Uniqueness for the actual convection operator follows from its identical symmetric diagonal. -/
theorem unique_slab {S : ℝ} (hS : 0 < S) (emb : Embeddings M b hν)
    (x y : Slab M S) (hi : x.1.1 = y.1.1)
    (hx : solves M b (-B) hS hν x) (hy : solves M b (-B) hS hν y) : x = y := by
  obtain ⟨c, e, hc⟩ := emb S hS
  have diag (v : H M) : NormalizedResponse.symmetrize B v v = B v v := by
    change (1/2:ℝ) • (B v v + B v v) = B v v
    module
  have sym {z : Slab M S} (hz : solves M b (-B) hS hν z) :
      CriticalLocal.EquationOn M b ν (NormalizedResponse.symmetrize B) z (Icc 0 S) := by
    filter_upwards [(solves_iff M b (-B) hS hν z).mp hz] with t ht
    rw [diag]
    exact ht
  exact CriticalLocal.unique M hS hν e hc _ (NormalizedResponse.symm B) x y hi (sym hx) (sym hy)

private def shorten {S R : ℝ} (hS : 0 < S) (hR : 0 < R) (le : S ≤ R) (y : Slab M R) : Slab M S :=
  CriticalLocal.restrictPath le (scale M).embed y hR hS

private theorem initial_shorten {S R : ℝ} (hS : 0 < S) (hR : 0 < R) (le : S ≤ R) (y : Slab M R) :
    (shorten M hS hR le y).1.1 = y.1.1 :=
  congrArg Prod.fst (CriticalLocal.restrict_fields le (scale M).embed y hR hS)

private theorem solve_shorten {S R : ℝ} (hS : 0 < S) (hR : 0 < R) (le : S ≤ R) (y : Slab M R)
    (hy : solves M b (-B) hR hν y) : solves M b (-B) hS hν (shorten M hS hR le y) :=
  restrict_solution M b B hν hS hR le y hy

private theorem trace_shorten {S R : ℝ} (hS : 0 < S) (hR : 0 < R) (le : S ≤ R) (y : Slab M R) :
    EqOn (trace M hS (shorten M hS hR le y)) (trace M hR y) (Icc 0 S) :=
  CriticalLocal.trace_restrict (scale M) hR le hS y

private theorem same_on_slab (emb : Embeddings M b hν) {S R : ℝ} (hS : 0 < S) (hR : 0 < R)
    (le : S ≤ R) (x : Slab M S) (y : Slab M R) (hi : x.1.1 = y.1.1)
    (hx : solves M b (-B) hS hν x) (hy : solves M b (-B) hR hν y) : x = shorten M hS hR le y :=
  unique_slab M b B hν hS emb x (shorten M hS hR le y) (hi.trans (initial_shorten M hS hR le y).symm) hx
    (solve_shorten M b B hν hS hR le y hy)

private theorem agree_le (emb : Embeddings M b hν) {S R : ℝ} (hS : 0 < S) (hR : 0 < R)
    (le : S ≤ R) (x : Slab M S) (y : Slab M R) (hi : x.1.1 = y.1.1)
    (hx : solves M b (-B) hS hν x) (hy : solves M b (-B) hR hν y) :
    EqOn (trace M hS x) (trace M hR y) (Icc 0 S) := by
  have eq := same_on_slab M b B hν emb hS hR le x y hi hx hy
  intro t ht
  exact (congrArg (fun z : Slab M S => trace M hS z t) eq).trans (trace_shorten M hS hR le y ht)

/-- A trace observed at a time belonging to a closed solution slab. -/
private def Observed (t : ℝ) (v : H M) := ∃ S, ∃ hS : 0 < S, ∃ x : Slab M S,
  x.1.1 = a ∧ solves M b (-B) hS hν x ∧ t ∈ Icc 0 S ∧ trace M hS x t = v

/-- The canonical trace at every time seen by a solution. -/
def velocity (t : ℝ) : H M := by
  classical
  exact if h : ∃ v, Observed M b B hν a t v then h.choose else 0

private def recover (v : H M) : H M := SpectralInterpolation.middle M (Function.invFun (J M) v)

private theorem recover_embed (v : H M) : recover M (J M v) = SpectralInterpolation.middle M v :=
  congrArg (SpectralInterpolation.middle M) (Function.leftInverse_invFun (StokesCausality.injective_embedding M) v)

/-- Recover the half-order field from the unique high-order preimage at
almost every time on each solution slab. -/
def middleField (t : ℝ) : H M := recover M (velocity M b B hν a t)

theorem velocity_eq (emb : Embeddings M b hν) {S : ℝ} (hS : 0 < S) (x : Slab M S)
    (hi : x.1.1 = a) (hx : solves M b (-B) hS hν x) :
    EqOn (trace M hS x) (velocity M b B hν a) (Icc 0 S) := by
  intro t ht
  have h : ∃ v, Observed M b B hν a t v := ⟨_, S, hS, x, hi, hx, ht, rfl⟩
  rw [velocity, dif_pos h]
  obtain ⟨R, hR, y, yi, hy, htR, hval⟩ := h.choose_spec
  apply Eq.trans _ hval
  rcases le_total S R with le | le
  · exact agree_le M b B hν emb hS hR le x y (hi.trans yi.symm) hx hy ht
  · exact (agree_le M b B hν emb hR hS le y x (yi.trans hi.symm) hy hx htR).symm

private theorem same_middle {S : ℝ} (hS : 0 < S) (x : Slab M S)
    (tr : EqOn (trace M hS x) (velocity M b B hν a) (Icc 0 S)) :
    mid M x =ᵐ[volume.restrict (Icc 0 S)] middleField M b B hν a := by
  filter_upwards [StokesEvaluation.trace_ae (scale M) hS x,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=S))] with t ht hr
  have uv : velocity M b B hν a t = J M (x.1.2.1 t) := (tr hr).symm.trans ht
  exact ((congrArg (recover M) uv).trans (recover_embed M _)).symm

/-- All solutions below a common cap have the same continuous trace and
the same almost-everywhere middle field, independent of the chosen slab. -/
theorem prefixes_of_reaches (emb : Embeddings M b hν) {T : ℝ}
    (existsSlab : ∀ S ∈ Ioo 0 T, Reaches M b B hν a S) :
    prefixes M b (-B) hν T a (velocity M b B hν a) (middleField M b B hν a) := by
  intro S hS hST
  obtain ⟨_, x, hi, hx⟩ := existsSlab S ⟨hS,hST⟩
  have tr := velocity_eq M b B hν a emb hS x hi hx
  exact ⟨x,hi,hx,tr,same_middle M b B hν a hS x tr⟩

/-- No finite supremum of existence times can survive strict extension of
the canonical compatible prefixes. Consequently the same trace reaches
every prescribed positive time. -/
theorem all_horizons (emb : Embeddings M b hν) (start : LocalStart M b (-B) ν hν)
    (extend : ∀ T, 0<T → ∀ u q, prefixes M b (-B) hν T a u q → Longer M b (-B) T ν hν a u) :
    ∀ S, 0 < S → Reaches M b B hν a S := by
  let times : Set ℝ := {S | Reaches M b B hν a S}
  have down {R S : ℝ} (hR : R ∈ times) (hS : 0 < S) (le : S ≤ R) : S ∈ times := by
    obtain ⟨hp,x,hi,hx⟩ := hR
    exact ⟨hS, shorten M hS hp le x, (initial_shorten M hS hp le x).trans hi,
      solve_shorten M b B hν hS hp le x hx⟩
  intro S hS
  by_contra hn
  have bound : BddAbove times := ⟨S, fun R hR => le_of_not_ge (fun le => hn (down hR hS le))⟩
  obtain ⟨R, hR, x, hi, hx⟩ := start a
  have mem : R ∈ times := ⟨hR,x,hi,hx⟩
  have hp := hR.trans_le (le_csSup bound mem)
  have below : ∀ r ∈ Ioo 0 (sSup times), Reaches M b B hν a r := by
    intro r hr
    obtain ⟨v,hv,lt⟩ := exists_lt_of_lt_csSup ⟨R,mem⟩ hr.2
    exact down hv hr.1 lt.le
  obtain ⟨L,hL,hgt,y,yi,hy,_⟩ := extend _ hp _ _ (prefixes_of_reaches M b B hν a emb below)
  exact (le_csSup bound (show L ∈ times from ⟨hL,y,yi,hy⟩)).not_gt hgt

#print axioms all_horizons
end
end AttackOnStokes.Bridges.CriticalLifetime
