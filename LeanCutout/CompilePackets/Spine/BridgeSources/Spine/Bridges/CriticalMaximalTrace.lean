import Spine.Bridges.CriticalGlobal

namespace AttackOnStokes.Bridges.CriticalMaximalTrace
open Set FourierTrace StokesSpectrum CriticalEndpoint CriticalLifetime

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)
variable (B : H M →L[ℝ] H M →L[ℝ] H M) {ν : ℝ} (hν : 0 < ν) (a : H M)

/-- Union of all closed time intervals on which the initial datum has a solved graph. -/
def domain : Set ℝ := {t | ∃ S, Reaches M b B hν a S ∧ t ∈ Icc 0 S}

/-- A physical graph trace starts at the specified datum, and each value it assigns
is realized by a critical solution with that datum. -/
def criticalPath (p : ℝ → Option (H M)) : Prop :=
  p 0 = some a ∧ ∀ t v, p t = some v → ∃ S, ∃ hS : 0 < S, ∃ x : Slab M S,
    x.1.1 = a ∧ solves M b (-B) hS hν x ∧ t ∈ Icc 0 S ∧ trace M hS x t = v

/-- The partial trace contains every local solution on its entire closed time interval. -/
def maximal (p : ℝ → Option (H M)) : Prop :=
  ∀ S, ∀ hS : 0 < S, ∀ x : Slab M S, x.1.1 = a → solves M b (-B) hS hν x →
    ∀ t ∈ Icc 0 S, p t = some (trace M hS x t)

/-- The native velocity on the maximal interval of existence, undefined outside it. -/
def canonical (t : ℝ) : Option (H M) := by
  classical
  exact if t ∈ domain M b B hν a then some (velocity M b B hν a t) else none

theorem canonical_of_reaches {t : ℝ} (ht : t ∈ domain M b B hν a) :
    canonical M b B hν a t = some (velocity M b B hν a t) := by
  classical
  exact if_pos ht

theorem canonical_outside {t : ℝ} (ht : t ∉ domain M b B hν a) :
    canonical M b B hν a t = none := by
  classical
  exact if_neg ht

theorem contains_prefix {s t : ℝ} (ht : t ∈ domain M b B hν a) (hs : s ∈ Icc 0 t) :
    s ∈ domain M b B hν a := by
  obtain ⟨S,hS,htS⟩ := ht
  exact ⟨S,hS,hs.1,hs.2.trans htS.2⟩

theorem canonical_maximal (emb : Embeddings M b hν) :
    maximal M b B hν a (canonical M b B hν a) := by
  intro S hS x hi hx t ht
  exact (canonical_of_reaches M b B hν a ⟨S,⟨hS,x,hi,hx⟩,ht⟩).trans
    (congrArg some ((velocity_eq M b B hν a emb hS x hi hx) ht).symm)

theorem canonical_path (emb : Embeddings M b hν) (start : LocalStart M b (-B) ν hν) :
    criticalPath M b B hν a (canonical M b B hν a) := by
  have maxPath := canonical_maximal M b B hν a emb
  constructor
  · obtain ⟨S,hS,x,hi,hx⟩ := start a
    have hz : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
    have iv : trace M hS x 0 = x.1.1 := by
      apply StokesCausality.injective_embedding M
      change (scale M).embed (StokesEvaluation.trace (scale M) hS x 0) = (scale M).embed x.1.1
      simpa only [intervalIntegral.integral_same,add_zero] using
        StokesEvaluation.trace_primitive (scale M) hS x 0 hz
    exact (maxPath S hS x hi hx 0 hz).trans (congrArg some (iv.trans hi))
  · intro t v hv
    by_cases ht : t ∈ domain M b B hν a
    · obtain ⟨S,⟨hS,x,hi,hx⟩,htS⟩ := ht
      exact ⟨S,hS,x,hi,hx,htS,Option.some.inj ((maxPath S hS x hi hx t htS).symm.trans hv)⟩
    · rw [canonical_outside M b B hν a ht] at hv
      contradiction

/-- Every critical path from the same datum is a restriction of a maximal one. -/
theorem greatest {p q : ℝ → Option (H M)}
    (hp : maximal M b B hν a p) (hq : criticalPath M b B hν a q)
    {t : ℝ} {v : H M} (h : q t = some v) : p t = some v := by
  obtain ⟨S,hS,x,hi,hx,ht,eq⟩ := hq.2 t v h
  exact (hp S hS x hi hx t ht).trans (congrArg some eq)

/-- The domain of every maximal physical path is exactly the union of solved slabs. -/
theorem domain_exact {p : ℝ → Option (H M)} (hm : maximal M b B hν a p)
    (hp : criticalPath M b B hν a p) (t : ℝ) :
    (∃ v, p t = some v) ↔ t ∈ domain M b B hν a := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨S,hS,x,hi,hx,ht,_⟩ := hp.2 t v hv
    exact ⟨S,⟨hS,x,hi,hx⟩,ht⟩
  · rintro ⟨S,⟨hS,x,hi,hx⟩,ht⟩
    exact ⟨_,hm S hS x hi hx t ht⟩

private theorem eq_of_compatible {p q : ℝ → Option (H M)}
    (pm : maximal M b B hν a p) (pp : criticalPath M b B hν a p)
    (qm : maximal M b B hν a q) (qp : criticalPath M b B hν a q) : p = q := by
  funext t
  cases e : p t with
  | none =>
    cases f : q t with
    | none => rfl
    | some v => cases e.symm.trans (greatest M b B hν a pm qp f)
  | some v => exact (greatest M b B hν a qm pp e).symm

/-- The actual local critical solver and uniqueness on overlapping closed slabs
construct one maximal physical trace for every datum, of arbitrary norm. -/
theorem existsUnique (emb : Embeddings M b hν) :
    ∃! p, maximal M b B hν a p ∧ criticalPath M b B hν a p := by
  obtain ⟨c,e,hc⟩ := emb 1 zero_lt_one
  have start := CriticalContinuation.localStart M b B zero_lt_one hν e hc
  have hm := canonical_maximal M b B hν a emb
  have hp := canonical_path M b B hν a emb start
  exact ⟨canonical M b B hν a,⟨hm,hp⟩,fun p h => eq_of_compatible M b B hν a h.1 h.2 hm hp⟩

theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n)) :
    ∃! p, maximal _ true (SpatialFlux.Euclidean.B n) hν a p ∧
      criticalPath _ true (SpatialFlux.Euclidean.B n) hν a p := by
  apply existsUnique
  intro S hS
  refine ⟨_, CriticalDuhamel.Euclidean.embedding n hS hν, ?_⟩
  unfold CriticalDuhamel.Euclidean.constant
  positivity

theorem periodic (n : ℕ) (hom : Bool) {ν : ℝ} (hν : 0 < ν)
    (a : H (CriticalPeriodic.M n hom)) :
    ∃! p, maximal _ (!hom) (SpatialFlux.Periodic.B n hom) hν a p ∧
      criticalPath _ (!hom) (SpatialFlux.Periodic.B n hom) hν a p := by
  apply existsUnique
  intro S hS
  refine ⟨_, CriticalDuhamel.Periodic.embedding n hom hS hν, ?_⟩
  unfold CriticalDuhamel.Periodic.constant
  positivity

/-- A datum reaching every positive horizon has maximal time domain exactly [0,∞). -/
theorem domain_of_all (reached : ∀ S, 0 < S → Reaches M b B hν a S) :
    domain M b B hν a = Ici 0 := by
  ext t
  constructor
  · rintro ⟨S,_,ht⟩
    exact ht.1
  · intro ht
    have hpos : 0 < t+1 := by linarith [show 0 ≤ t from ht]
    exact ⟨t+1,reached _ hpos,ht,by linarith⟩

#print axioms euclidean
#print axioms periodic
#print axioms greatest
#print axioms domain_exact
#print axioms domain_of_all

end
end AttackOnStokes.Bridges.CriticalMaximalTrace
