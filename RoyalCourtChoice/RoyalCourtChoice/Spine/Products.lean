import RoyalCourtChoice.Spine.Carrier

/-!
The domain is the topological disjoint union of the powers of the real set.
Tests only compare three inputs in a common component. Repetitions are allowed.
-/

noncomputable section
namespace RoyalCourtChoice
set_option autoImplicit false
universe u v

abbrev Domain {L : Type u} (I : L → Type v) := Σ l : L, (I l → Point)

def Admissible {L : Type u} (I : L → Type v) (c : Domain I → Bool) : Prop :=
  ∀ (l : L) (x y z : I l → Point), (∀ i, Test (x i) (y i) (z i)) →
    ¬ (c ⟨l,x⟩ = c ⟨l,y⟩ ∧ c ⟨l,y⟩ = c ⟨l,z⟩)

def RCFor {L : Type u} (I : L → Type v) : Prop :=
  ∃ c : Domain I → Bool, Continuous c ∧ Admissible I c

def RoyalCourt : Prop :=
  ∀ (L : Type u) (I : L → Type v), (∀ l, Nonempty (I l)) → RCFor I

/-- Write a single coloring directly from the relation. The proof at one
component eliminates its unique witness only to establish a proposition. -/
theorem real_of_graph {L : Type u} {I : L → Type v} (h : HasGraph I) : RCFor I := by
  classical
  obtain ⟨G, hG⟩ := h
  let c : Domain I → Bool := fun p =>
    if ∃ i : I p.1, G p.1 i ∧ bit (p.2 i) = true then true else false
  have he (l : L) (i : I l) (hi : G l i) (hu : ∀ j, G l j → j = i)
      (x : I l → Point) : c ⟨l, x⟩ = bit (x i) := by
    have hh : (∃ j, G l j ∧ bit (x j) = true) ↔ bit (x i) = true := by
      constructor
      · rintro ⟨j, hj, hj'⟩
        rw [hu j hj] at hj'
        exact hj'
      · exact fun hbit => ⟨i, hi, hbit⟩
    change (if ∃ j, G l j ∧ bit (x j) = true then true else false) = bit (x i)
    cases hb : bit (x i) with
    | false =>
      apply if_neg
      intro hx
      have heq := hh.mp hx
      rw [hb] at heq
      cases heq
    | true => exact if_pos (hh.mpr hb)
  refine ⟨c, continuous_sigma_iff.mpr ?_, ?_⟩
  · intro l
    obtain ⟨i, hi, hu⟩ := hG l
    have e : (fun x : I l → Point => c ⟨l, x⟩) = fun x => bit (x i) :=
      funext (he l i hi hu)
    rw [e]
    exact continuous_bit.comp (continuous_apply i)
  · intro l x y z ht
    obtain ⟨i, hi, hu⟩ := hG l
    rw [he l i hi hu x, he l i hi hu y, he l i hi hu z]
    exact bit_separates (ht i)

/-- A discrete-valued continuous function is fixed at x by finitely many
coordinates. No compactness theorem for an arbitrary product is needed. -/
theorem finite_control {J : Type v} {f : (J → Point) → Bool}
    (hf : Continuous f) (x : J → Point) :
    ∃ s : Finset J, ∀ y : J → Point, (∀ i ∈ s, y i = x i) → f y = f x := by
  have ho : IsOpen (f ⁻¹' ({f x} : Set Bool)) := continuous_discrete_rng.mp hf (f x)
  obtain ⟨s, U, hU, hsub⟩ := isOpen_pi_iff.mp ho x (by rfl)
  refine ⟨s, ?_⟩
  intro y hy
  have hm : y ∈ (s : Set J).pi U := by
    intro i hi
    rw [hy i (Finset.mem_coe.mp hi)]
    exact (hU i (Finset.mem_coe.mp hi)).2
  exact hsub hm

/-- Only the two extremal points of K enter the reverse implication. -/
def vertex (p : Prop) : Point := by
  classical
  exact if p then upper else lower

private theorem opposite_sum (p q : Prop) (h : ¬ (p ↔ q)) :
    (vertex p).val + (vertex q).val = lo + hi := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] at h
  all_goals simp [vertex, hp, hq, lower, upper, add_comm]

theorem test_vertices {p q r : Prop} (h : Mixed p q r) :
    Test (vertex p) (vertex q) (vertex r) := by
  by_cases hpq : p ↔ q
  · have he := opposite_sum q r (fun e => h ⟨hpq,e⟩)
    refine ⟨vertex p, ?_⟩
    linarith only [he]
  · exact ⟨vertex r, by rw [opposite_sum p q hpq]⟩

def restrictColor {J : Type v} (f : (J → Point) → Bool) (x : J → Prop) : Prop :=
  f (fun i => vertex (x i)) = true

private theorem bool_agree {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem restrict_local {J : Type v} {f : (J → Point) → Bool} (hf : Continuous f)
    (x : J → Prop) : Cube.Local (restrictColor f) x := by
  obtain ⟨s, hs⟩ := finite_control hf (fun i => vertex (x i))
  refine ⟨s.toList, ?_⟩
  intro y hxy
  have he : f (fun i => vertex (y i)) = f (fun i => vertex (x i)) := by
    apply hs
    intro i hi
    exact congrArg vertex (propext (hxy i (Finset.mem_toList.mpr hi))).symm
  unfold restrictColor
  rw [he]

theorem cube_of_real {L : Type u} {I : L → Type v} (h : RCFor I) : CubeFamily I := by
  obtain ⟨c, hc, ha⟩ := h
  refine ⟨fun l => restrictColor (fun x : I l → Point => c ⟨l,x⟩), ?_⟩
  intro l
  constructor
  · intro x y z hxyz he
    exact ha l (fun i => vertex (x i)) (fun i => vertex (y i)) (fun i => vertex (z i))
      (fun i => test_vertices (hxyz i)) ⟨bool_agree he.1, bool_agree he.2⟩
  · exact restrict_local (continuous_sigma_iff.mp hc l)

theorem graph_of_real {L : Type u} {I : L → Type v} (h : RCFor I) : HasGraph I :=
  graph_of_cube Classical.em (cube_of_real h)

end RoyalCourtChoice
end
