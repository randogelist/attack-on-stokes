import RoyalCourtHistory.Supply.Start
import RoyalCourtHistory.Supply.Recursion
import RoyalCourtHistory.Supply.Separate
import RoyalCourtHistory.Supply.SeqStep

/-! Both applications of the simultaneous construction use the same set of tasks. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Classical Cardinal

abbrev Job := (Idx × Bool × (ℕ → ℕ)) ⊕ (ℕ → Test)

/-- Every membership bit is tested in both directions. -/
def side (i : Idx) (b : Bool) (x : Labels) : Prop :=
  if b = true then i ∈ x else i ∉ x

def need (π : ℕ → ℕ) : Job → (Labels → Point) → Prop
  | .inl (i,b,f), W => Separates (side i b) f W
  | .inr d, W => ∀ x, OKSeq π d (W x)

theorem job_size : #Job ≤ 𝔠 := by
  have prod_bound {A C : Type} (hA : #A ≤ 𝔠) (hC : #C ≤ 𝔠) : #(A × C) ≤ 𝔠 := by
    rw [← Cardinal.mul_def]
    exact (mul_le_mul' hA hC).trans_eq Cardinal.continuum_mul_self
  have seq_bound {A : Type} (hA : #A ≤ 𝔠) : #(ℕ → A) ≤ 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mk_nat]
    exact (Cardinal.power_le_power_right hA).trans_eq Cardinal.continuum_power_aleph0
  have hnat : #ℕ ≤ 𝔠 := Cardinal.mk_nat.trans_le Cardinal.aleph0_le_continuum
  have hbool : #Bool ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  have ht : #Test ≤ 𝔠 := idx_size.le
  unfold Job
  rw [← Cardinal.add_def]
  exact (add_le_add (prod_bound idx_size.le (prod_bound hbool (seq_bound hnat)))
    (seq_bound ht)).trans_eq Cardinal.continuum_add_self

theorem independent {π : ℕ → ℕ} {W : Labels → Point} (h : ∀ j, need π j W)
    {x y : Labels} (hne : x ≠ y) : ¬ RK (W x) (W y) := by
  rintro ⟨f,hf⟩
  apply hne
  apply Set.ext
  intro i
  constructor
  · intro hx
    by_contra hy
    have hs : Separates (side i true) f W := h (.inl (i,true,f))
    exact hs y x (by simpa [side] using hy) (by simpa [side] using hx) hf
  · intro hy
    by_contra hx
    have hs : Separates (side i false) f W := h (.inl (i,false,f))
    exact hs y x (by simpa [side] using hy) (by simpa [side] using hx) hf

theorem other_label (x : Labels) : ∃ y : Labels, x ≠ y := by
  refine ⟨xᶜ,?_⟩
  intro e
  have h : (∅ : Idx) ∈ x ↔ (∅ : Idx) ∉ x := Set.ext_iff.mp e ∅
  have hn : (∅ : Idx) ∉ x := fun a => h.mp a a
  exact hn (h.mpr hn)

theorem realize_jobs {π : ℕ → ℕ} {B : Rule}
    (valid : ∀ p : Pattern, ∃ U, Holds U B ∧ U.large (p.test π)) :
    ∃ W : Labels → Point, (∀ x, Holds (W x) B) ∧ ∀ j, need π j W := by
  have step (j : Job) (κ : Cardinal.{0}) (hk : ℵ₀ ≤ κ) (hlt : κ < 𝔠)
      (H : Record) (hs : Small κ H) (hg : Good π B H) :
      ∃ J : Record, Extends H J ∧ Small κ J ∧ Good π B J ∧
        ∀ W, Fits B J W → need π j W := by
    rcases j with ⟨i,b,f⟩ | d
    · exact separateStep π B (side i b) f κ hk hlt H hs hg
    · exact seqStep π B d κ hk hlt H hs hg
  exact simultaneous valid job_size (need π) step

/-- A common lower bound that equals one label would make that label
comparable to every other label. This works for either projection. -/
theorem strict_upper {W : Labels → Point}
    (avoid : ∀ ⦃i j⦄, i ≠ j → ¬ RK (W i) (W j)) {u : Orbit}
    (low : ∀ i, u ≤ cls (W i)) (x : Labels) : u < cls (W x) := by
  obtain ⟨y,hxy⟩ := other_label x
  apply lt_of_le_not_ge (low x)
  exact fun h => avoid hxy (cls_le.mp (h.trans (low y)))

theorem construct (π : ℕ → ℕ) (K : Rule)
    (liftK : ∀ V : Point, Free V → ∃ U : Point, Holds U K ∧ Push U π V)
    (B : Set Orbit) (hB : #B ≤ #Idx) :
    ∃ W : Labels → Point, (∀ x, Holds (W x) K) ∧ (∀ x, Free (image (W x) π)) ∧
      (∀ x, Relative π (W x)) ∧ (∀ ⦃x y⦄, x ≠ y → ¬ RK (W x) (W y)) ∧
      ∀ x, ∀ u ∈ B, u < cls (W x) := by
  let c := start π K liftK B hB
  obtain ⟨W,hw,hh⟩ := realize_jobs c.valid
  have avoid : ∀ ⦃x y⦄, x ≠ y → ¬ RK (W x) (W y) :=
    fun {x y} h => independent hh h
  refine ⟨W,fun x => c.forget _ (hw x),fun x => c.free _ (hw x),
    fun x => relative (fun d => hh (.inr d) x),avoid,?_⟩
  intro x u hu
  exact strict_upper avoid (u := u) (fun i => c.lower _ (hw i) u hu) x

end
end RoyalCourtHistory.Supply
