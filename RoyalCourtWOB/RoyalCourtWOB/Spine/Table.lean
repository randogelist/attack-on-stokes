import RoyalCourtWOB.Spine.Projection

/-!
One real suffices to describe all finite windows of one digit test.
The table records extendible finite observations, so no sequence of
window bounds or of extensions has to be chosen.
-/
namespace RoyalCourtWOB.Codes

set_option autoImplicit false
noncomputable section

def snapshot {α : Type} (f : ℕ → α) : ℕ → List α
  | 0 => []
  | d + 1 => f d :: snapshot f d

theorem snapshot_agree {α : Type} {f g : ℕ → α} {d : ℕ}
    (h : snapshot f d = snapshot g d) : ∀ i < d, f i = g i := by
  induction d with
  | zero =>
    intro i hi
    omega
  | succ d ih =>
    change f d :: snapshot f d = g d :: snapshot g d at h
    obtain ⟨hl, hr⟩ := List.cons.inj h
    intro i hi
    by_cases he : i = d
    · subst i
      exact hl
    · exact ih hr i (by omega)

abbrev TestBox := ℕ × ℕ × ℕ × List Bool × List (List Bool)

def testBox (k n d : ℕ) (x : Vertex) (y : Tape) : TestBox :=
  (k, n, d, snapshot x d, snapshot (fun i => snapshot (y i) d) d)

def testTable (P : DigitTest) : Set ℕ :=
  {m | ∃ (k n d : ℕ) (x : Vertex) (y : Tape),
    P k n x y ∧ Encodable.encode (testBox k n d x y) = m}

def decodeTable (z : Set ℕ) : DigitTest :=
  fun k n x y => ∀ d, Encodable.encode (testBox k n d x y) ∈ z

theorem decode_table {P : DigitTest} (hp : Windowed P) :
    decodeTable (testTable P) = P := by
  funext k n x y
  apply propext
  constructor
  · intro h
    obtain ⟨d, hd⟩ := hp k n
    obtain ⟨k', n', d', v, w, hv, he⟩ := h d
    have hh : testBox k' n' d' v w = testBox k n d x y :=
      Encodable.encode_injective he
    have hk : k' = k := congrArg (fun t : TestBox => t.1) hh
    have hn : n' = n := congrArg (fun t : TestBox => t.2.1) hh
    have ht : d' = d := congrArg (fun t : TestBox => t.2.2.1) hh
    subst k'
    subst n'
    subst d'
    have hx : snapshot v d = snapshot x d :=
      congrArg (fun t : TestBox => t.2.2.2.1) hh
    have hy : snapshot (fun i => snapshot (w i) d) d =
        snapshot (fun i => snapshot (y i) d) d :=
      congrArg (fun t : TestBox => t.2.2.2.2) hh
    refine (hd v x w y (snapshot_agree hx) ?_).mp hv
    intro i hi
    exact snapshot_agree (snapshot_agree hy i hi)
  · intro h d
    exact ⟨k, n, d, x, y, h, rfl⟩

/-- Closure under a fixed operation whose parameters are an internal
family and a real. There is no parameter ranging over arbitrary tests. -/
def TableClosed (M : Z → Prop) : Prop :=
  ∀ (A : Family) (z : Set ℕ), M (familyCode A) → M (realCode z) →
    M (familyCode (projectFamily A (decodeTable z)))

theorem TableClosed.projection {M : Z → Prop} (h : TableClosed M)
    (ctx : SharedReals M) : ProjectionClosed M := by
  intro A P ha hp
  have hm := h A (testTable P) ha (ctx.real (testTable P))
  rw [decode_table hp] at hm
  exact hm

/-- The internal power set here is specified by its membership rule.
This small fragment does not express all of ZF. -/
structure InnerFragment (M : Z → Prop) : Prop where
  transit : ∀ x y, M x → y ∈ x → M y
  reals : ∀ s, M (realCode s)
  powerObject : ∃ p, M p ∧ ∀ z, z ∈ p ↔ M z ∧ z ⊆ omegaSet
  tables : TableClosed M

theorem InnerFragment.shared {M : Z → Prop} (h : InnerFragment M) : SharedReals M := by
  obtain ⟨p, hp, hm⟩ := h.powerObject
  have he : p = ZFSet.powerset omegaSet := by
    apply ZFSet.ext
    intro z
    rw [hm z, ZFSet.mem_powerset]
    constructor
    · exact fun hz => hz.2
    · intro hz
      obtain ⟨s, hs⟩ := realCode_surj hz
      exact ⟨hs ▸ h.reals s, hz⟩
  exact ⟨h.transit, he ▸ hp⟩

theorem InnerFragment.projection {M : Z → Prop} (h : InnerFragment M) :
    ProjectionClosed M :=
  h.tables.projection h.shared

end
end RoyalCourtWOB.Codes
