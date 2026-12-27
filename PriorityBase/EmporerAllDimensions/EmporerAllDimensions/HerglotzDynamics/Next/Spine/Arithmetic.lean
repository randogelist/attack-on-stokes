import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX41

/-! A finite rational comparison and an explicit enumeration for (92)–(95).
The construction removes the need to supply a separate exhaustive machine.
The identification of the rational inputs with the analytic square remains
an input, including the computation of its signed crossing count. -/
set_option autoImplicit false
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next

structure PolygonInput where
  radiusSq : ℚ
  values : Finset ℚ
  winding : ℤ

def PolygonInput.check (p : PolygonInput) (n h : ℕ) : Bool :=
  decide (1 ≤ n ∧ 1 ≤ h ∧ (∀ r ∈ p.values, p.radiusSq < r) ∧ 1 ≤ p.winding)

/-- Each candidate index is visited at the time given by the inverse pairing. -/
def polygonSearch (p : ℕ → ℕ → ℕ → ℕ → PolygonInput) (j t : ℕ) : Bool :=
  let i := (Nat.unpair t).1
  let nh := Nat.unpair (Nat.unpair t).2
  (p j i nh.1 nh.2).check nh.1 nh.2

theorem polygonSearch_at (p : ℕ → ℕ → ℕ → ℕ → PolygonInput) (j i n h : ℕ) :
    polygonSearch p j (Nat.pair i (Nat.pair n h)) = (p j i n h).check n h := by
  simp only [polygonSearch, Nat.unpair_pair]

noncomputable section
open scoped Classical

structure Represents (p : PolygonInput) (S : Winding.Square) (n h : ℕ) : Prop where
  radius : (p.radiusSq : ℝ) = S.radius n h ^ 2
  winding : p.winding = S.wind n h
  values : ∀ y : ℝ, (∃ r ∈ p.values, (r : ℝ) = y) ↔
    ∃ z ∈ S.vertices h, ‖S.poly n z‖ ^ 2 = y

theorem polygon_check_iff {p : PolygonInput} {S : Winding.Square} {n h : ℕ}
    (a : Represents p S n h) : p.check n h = true ↔ S.passes n h := by
  have hc : (∀ r ∈ p.values, p.radiusSq < r) ↔ S.clear n h := by
    constructor
    · intro hr z hz
      obtain ⟨r,hrm,he⟩ := (a.values _).mpr ⟨z,hz,rfl⟩
      rw [← he, ← a.radius]
      exact_mod_cast hr r hrm
    · intro hs r hr
      obtain ⟨z,hz,he⟩ := (a.values _).mp ⟨r,hr,rfl⟩
      have hh := hs z hz
      rw [he, ← a.radius] at hh
      exact_mod_cast hh
  rw [PolygonInput.check, decide_eq_true_eq, hc, a.winding]
  rfl

structure PolygonFamily where
  line : ℕ → Prop
  square : ℕ → ℕ → Winding.Square
  chart : ∀ j i, 0 < (square j i).zeros → ¬ line j
  isolate : ∀ j, ¬ line j → ∃ i, 0 < (square j i).zeros ∧
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ (square j i).boundary, η ≤ ‖(square j i).f z‖
  input : ℕ → ℕ → ℕ → ℕ → PolygonInput
  exact_input : ∀ j i n h, Represents (input j i n h) (square j i) n h

def PolygonFamily.search (P : PolygonFamily) : FieldSearch where
  line := P.line
  square := P.square
  chart_sound := P.chart
  isolate := P.isolate
  halt := polygonSearch P.input
  valid := by
    intro j t ht
    let i := (Nat.unpair t).1
    let nh := Nat.unpair (Nat.unpair t).2
    exact ⟨i,nh.1,nh.2,(polygon_check_iff (P.exact_input j i nh.1 nh.2)).mp ht⟩
  exhaustive := by
    intro j i n h hp
    refine ⟨Nat.pair i (Nat.pair n h), ?_⟩
    rw [polygonSearch_at, polygon_check_iff (P.exact_input j i n h)]
    exact hp

theorem polygon_family_iff (P : PolygonFamily) :
    (∀ j, P.line j) ↔ ∀ j i n h, (P.input j i n h).check n h = false := by
  constructor
  · intro hl j i n h
    cases he : (P.input j i n h).check n h with
    | false => rfl
    | true =>
      have hp := (polygon_check_iff (P.exact_input j i n h)).mp he
      exact (P.chart j i ((P.square j i).sound hp) (hl j)).elim
  · intro hn
    apply P.search.allLine_iff_nonhalting.mpr
    rintro ⟨j,t,ht⟩
    obtain ⟨i,n,h,hp⟩ := P.search.valid j t ht
    have hc := (polygon_check_iff (P.exact_input j i n h)).mpr hp
    rw [hn] at hc
    contradiction

/-- The project split remains conditional on its family identifications.
The Dedekind conjunct now consists of finite rational tests only. -/
theorem selected_polygon_iff (P : PolygonFamily) (U C G H F M : Prop)
    (necessary : U → P.search.allLine) (descent : P.search.allLine → C)
    (presented : C → (U ↔ P.search.allLine ∧ G ∧ H ∧ F ∧ M)) :
    U ↔ (∀ j i n h, (P.input j i n h).check n h = false) ∧ G ∧ H ∧ F ∧ M := by
  have he : P.search.allLine ↔ ∀ j i n h, (P.input j i n h).check n h = false :=
    polygon_family_iff P
  rw [selected_iff U _ C G H F M necessary descent presented, he]

end
end EmporerAllDimensions.HerglotzDynamics.Cross.Next
