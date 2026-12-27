import LihWang.WX02.Obligations
import LihWang.WX02.Spine.Quarter
import LihWang.WX02.Spine.TableProof

/-! Separating the order split from the two remaining proof obligations. -/
namespace LihWang.WX02
open SixReplay
variable {n : ℕ}

theorem six_active {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 7 ≤ n) (hA : DS A) (hs : SixActive A) : HalfChord A :=
  six_active_of_inputs (replay_of_tables tableIdentities) hn hA hs

theorem six_active_margin {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 7 ≤ n) (hA : DS A) (hs : RowSupport A 6)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    scale A * t * (1-t) / 40000 ≤
      (1-t) * d n + t * A.permanent - line A t :=
  six_margin_of_tables tableIdentities hn hA hs ht hu

theorem main_six_active {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 7 ≤ n) (hA : DS A) (hs : SixActive A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  public_of_halfChord (six_active hn hA hs) α hl hu

/-- Exact characterization for the unrestricted high orders, with
no low-order assumption on either side of the equivalence. -/
theorem high_orders_iff :
    (∀ m : ℕ, 7 ≤ m → ∀ A : Matrix (Fin m) (Fin m) ℝ, DS A → HalfChord A) ↔
      ResidualQuarter := by
  rw [← comparisonInputs_iff_quarter, comparisonInputs_iff_residual]
  constructor
  · intro h k B hk hB _ _ _
    exact h _ hk B hB
  · intro h m hm A hA
    apply halfChord_of_positive (by omega) hA
    intro B hB hp
    by_cases h6 : SixActive B
    · exact six_active hm hB h6
    by_cases h12 : TwelveRange B
    · obtain ⟨r,hr,hd⟩ := h12
      exact twelve_active (by omega) hB hr hd
    cases m with
    | zero => omega
    | succ k => exact h k B hm hB hp h6 h12

theorem main_reduced (s : SmallReplay.Identities) (hc : ResidualQuarter)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  main_tables (SmallReplay.inputs s) tableIdentities (comparisonInputs_iff_quarter.mpr hc) A hn hA α hl hu

#check tableIdentities
#check main_six_active
#check high_orders_iff
#check main_reduced

end LihWang.WX02
