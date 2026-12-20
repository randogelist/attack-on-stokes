import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Union

/-!
# WX-03. Adding one available vector per step

The procedure keeps distinct partial sums. It permits the same
vector at several positions. Each attainable sum can be expanded
to an ordered list of the requested length.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.SumSearch

variable {G : Type} [AddCommMonoid G] [DecidableEq G] (A : Finset G)

def steps : ℕ → Finset G
  | 0 => {0}
  | n + 1 => A.biUnion fun a => (steps n).image (a + ·)

theorem mem_step {n : ℕ} {x : G} :
    x ∈ steps A (n + 1) ↔ ∃ a ∈ A, ∃ y ∈ steps A n, a + y = x := by
  simp only [steps, Finset.mem_biUnion, Finset.mem_image]

theorem mem_steps {n : ℕ} {x : G} :
    x ∈ steps A n ↔ ∃ f : Fin n → G, (∀ i, f i ∈ A) ∧ (∑ i, f i) = x := by
  induction n generalizing x with
  | zero =>
    rw [steps, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
    · rintro ⟨f, _, hf⟩
      simpa using hf.symm
  | succ n ih =>
    rw [mem_step]
    constructor
    · rintro ⟨a, ha, y, hy, hx⟩
      obtain ⟨f, hf, he⟩ := ih.mp hy
      refine ⟨Fin.cons a f, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using hf j
      · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, he] using hx
    · rintro ⟨f, hf, he⟩
      rw [Fin.sum_univ_succ] at he
      exact ⟨f 0, hf 0, _, ih.mpr ⟨fun i => f i.succ, fun i => hf _, rfl⟩, he⟩

theorem steps_mono {A D : Finset G} (h : A ⊆ D) (n : ℕ) : steps A n ⊆ steps D n := by
  intro x hx
  obtain ⟨f, hf, he⟩ := (mem_steps _).mp hx
  exact (mem_steps _).mpr ⟨f, fun i => h (hf i), he⟩

theorem step_bound (n : ℕ) : (steps A n).card ≤ A.card ^ n := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps, pow_succ']
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _a ∈ A, A.card ^ n :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans ih
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end Secondgen.Admission.OddURH.WX03.SumSearch

end
