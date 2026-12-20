import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03SumSearch

/-!
# WX-03. Reserve one occurrence of the prescribed object

A successful search must still contain the requested object when
several letters map to one vector. The tail has no such constraint.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.SumSearch

variable {G : Type} [AddCommMonoid G] [DecidableEq G] (A D : Finset G)

def lengths (a : G) (d : ℕ) : Finset ℕ :=
  (Finset.range (d + 1)).filter fun k =>
    0 < k ∧ ∃ x ∈ steps A (k - 1), a + x ∈ D

theorem mem_lengths {a : G} {d k : ℕ} :
    k ∈ lengths A D a d ↔ k ≤ d ∧ 0 < k ∧ ∃ x ∈ steps A (k - 1), a + x ∈ D := by
  simp only [lengths, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

variable {I : Type} (v : I → G) (ha : ∀ a, a ∈ A ↔ ∃ i, v i = a)

include ha in
theorem indexed (L : I) {d k : ℕ} :
    k ∈ lengths A D (v L) d ↔
      k ≤ d ∧ ∃ f : Fin k → I, (∃ i, f i = L) ∧ (∑ i, v (f i)) ∈ D := by
  rw [mem_lengths]
  cases k with
  | zero =>
    constructor
    · exact fun h => (Nat.lt_irrefl _ h.2.1).elim
    · rintro ⟨_, _, ⟨i, _⟩, _⟩
      exact Fin.elim0 i
  | succ k =>
    rw [Nat.add_sub_cancel]
    constructor
    · rintro ⟨hd, _, x, hx, ht⟩
      obtain ⟨u, hu, he⟩ := (mem_steps _).mp hx
      choose g hg using fun i => (ha _).mp (hu i)
      refine ⟨hd, Fin.cons L g, ⟨0, by simp⟩, ?_⟩
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hg, he] using ht
    · rintro ⟨hd, f, ⟨j, hj⟩, ht⟩
      rw [Fin.sum_univ_succAbove (fun i => v (f i)) j, hj] at ht
      refine ⟨hd, Nat.succ_pos _, _, (mem_steps _).mpr
        ⟨fun i => v (f (j.succAbove i)), ?_, rfl⟩, ht⟩
      exact fun _ => (ha _).mpr ⟨_, rfl⟩

theorem lengths_mono {A A' D D' : Finset G} {d d' : ℕ} {a : G}
    (hA : A ⊆ A') (hD : D ⊆ D') (hd : d ≤ d') :
    lengths A D a d ⊆ lengths A' D' a d' := by
  intro k hk
  obtain ⟨hle, hpos, x, hx, he⟩ := (mem_lengths _ _).mp hk
  exact (mem_lengths _ _).mpr ⟨hle.trans hd, hpos, x, steps_mono hA _ hx, hD he⟩

end Secondgen.Admission.OddURH.WX03.SumSearch

end
