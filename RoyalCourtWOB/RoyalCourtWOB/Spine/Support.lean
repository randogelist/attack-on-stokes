import RoyalCourtWOB.Spine.TwoStep

/-!
The obstruction only uses localization of the assertion that some
tail condition is positive. No uniform name for that condition or
localization of comparisons of two names is required on this route.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

structure TailSupport (S : Stage) (c : Vertex → Prop) where
  Condition : Vertex → Type
  tail : ∀ y, BitForcing (Condition y)
  homogeneous : ∀ y, (tail y).LocalHomogeneous
  trace : ∀ y, S.generic y → Nonempty (GenericBit (tail y) (c (S.point y)))
  startTree : ∃ T, S.tree T
  openSupport : S.BranchOpen (fun y => ∃ q, (tail y).positive q)

variable {S : Stage} {c : Vertex → Prop}

/-- The more detailed presentation implies the support hypothesis by
localizing just one name witnessing positivity at the given branch. -/
def TwoStep.support (R : TwoStep S c) : TailSupport S c where
  Condition := R.Condition
  tail := R.tail
  homogeneous := R.homogeneous
  trace := R.trace
  startTree := R.startTree
  openSupport := by
    rintro T ht y hy hg ⟨q, hq⟩
    obtain ⟨m, hm⟩ := R.full y hg q
    subst q
    obtain ⟨U, hu, hut, hyu, hp⟩ := R.positiveLocal m T ht y hy hg hq
    exact ⟨U, hu, hut, hyu, fun z hz hgz => ⟨R.valAt m z, hp z hz hgz⟩⟩

theorem TailSupport.support_iff (R : TailSupport S c) (y : Vertex) (hg : S.generic y) :
    (∃ q, (R.tail y).positive q) ↔ c (S.point y) := by
  obtain ⟨g⟩ := R.trace y hg
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨q, b, hb, hv⟩ := g.truth
    have he : b = true :=
      ((R.tail y).toLaw (R.homogeneous y)).unique
        (p := q) (q := p) (b := b) (d := true) hb hp
    exact hv.mpr he
  · intro hc
    obtain ⟨p, _, hm⟩ := g.value.mp hc
    exact ⟨p, g.sound p hm⟩

/-- If there is a positive branch, shrink around it. Otherwise every
generic branch of the initial tree votes false, using any condition. -/
def TailSupport.reading (R : TailSupport S c) : TailReading S c where
  Condition := R.Condition
  law y := (R.tail y).toLaw (R.homogeneous y)
  truth := by
    intro y hg
    obtain ⟨g⟩ := R.trace y hg
    exact g.truth
  decision := by
    obtain ⟨T, ht⟩ := R.startTree
    by_cases h : ∃ y ∈ T, S.generic y ∧ ∃ q, (R.tail y).positive q
    · obtain ⟨y, hy, hg, hp⟩ := h
      obtain ⟨U, hu, _, _, hpos⟩ := R.openSupport T ht y hy hg hp
      refine ⟨U, true, hu, ?_⟩
      intro z hz hgz
      exact hpos z hz hgz
    · refine ⟨T, false, ht, ?_⟩
      intro z hz hg
      obtain ⟨g⟩ := R.trace z hg
      obtain ⟨p, _, _, _⟩ := g.truth
      refine ⟨p, ?_⟩
      intro q _ hq
      exact h ⟨z, hz, hg, q, hq⟩

/-- A direct route without the intermediate two-step decision. -/
theorem TailSupport.open_color (R : TailSupport S c) :
    S.BranchOpen (fun y => c (S.point y)) := by
  intro T ht y hy hg hc
  obtain ⟨U, hu, hut, hyu, hp⟩ := R.openSupport T ht y hy hg ((R.support_iff y hg).mpr hc)
  exact ⟨U, hu, hut, hyu, fun z hz hgz => (R.support_iff z hgz).mp (hp z hz hgz)⟩

theorem edge_of_open_color {G : Graph} (tr : Transport S) (hm : MatchBelow S G)
    (start : ∃ T, S.tree T) (ho : S.BranchOpen (fun y => c (S.point y))) :
    ∃ e, G e ∧ (c e.1 ↔ c e.2) := by
  obtain ⟨T, ht⟩ := start
  by_cases h : ∃ y ∈ T, S.generic y ∧ c (S.point y)
  · obtain ⟨y, hy, hg, hc⟩ := h
    obtain ⟨U, hu, _, _, hp⟩ := ho T ht y hy hg hc
    obtain ⟨v, w, hv, hw, hgv, hgw, _, he⟩ := matched_generics tr hm hu
    exact ⟨(S.point v, S.point w), he, fun _ => hp w hw hgw, fun _ => hp v hv hgv⟩
  · obtain ⟨v, w, hv, hw, hgv, hgw, _, he⟩ := matched_generics tr hm ht
    exact ⟨(S.point v, S.point w), he,
      fun hc => (h ⟨v,hv,hgv,hc⟩).elim, fun hc => (h ⟨w,hw,hgw,hc⟩).elim⟩

end RoyalCourtWOB
