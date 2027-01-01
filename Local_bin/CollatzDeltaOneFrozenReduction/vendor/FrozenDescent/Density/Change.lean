/- Adapted from Level.Descent.Density.Change by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Law

/-! A finite change of variables for the binary recursion. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens.Level.FixedTime

variable {m n : ℕ} {f : ℕ → ℝ}

theorem even_bij (g : ℕ → ℝ) (m n : ℕ) :
    (∑ x ∈ Ico m n, g (2 * x)) =
    ∑ y ∈ (Ico (2 * m) (2 * n)).filter (fun y => ¬ Odd y), g y := by
  refine sum_bij' (fun x _ => 2 * x) (fun y _ => y / 2) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    obtain ⟨hm,hn⟩ := mem_Ico.mp hx
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩, by rw [Nat.odd_iff]; omega⟩
  · intro y hy
    obtain ⟨h,hp⟩ := mem_filter.mp hy
    obtain ⟨hm,hn⟩ := mem_Ico.mp h
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro x _
    omega
  · intro y hy
    have := (mem_filter.mp hy).2
    rw [Nat.odd_iff] at this
    omega

theorem odd_bij (g : ℕ → ℝ) (m n a b : ℕ)
    (h : ∀ y, Odd y → (m ≤ tmap y ∧ tmap y < n ↔ a ≤ y ∧ y < b)) :
    (∑ x ∈ (Ico m n).filter (fun x => x % 3 = 2), g (back x)) =
      ∑ y ∈ (Ico a b).filter Odd, g y := by
  refine sum_bij' (fun x _ => back x) (fun y _ => tmap y) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨ho,he,_⟩ := back_step h2
    exact mem_filter.mpr ⟨mem_Ico.mpr ((h _ ho).mp (he.symm ▸ mem_Ico.mp h1)),ho⟩
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_Ico.mpr ((h _ h2).mpr (mem_Ico.mp h1)), (step_back h2).1⟩
  · intro x hx
    exact (back_step (mem_filter.mp hx).2).2.1
  · intro y hy
    exact (step_back (mem_filter.mp hy).2).2.1

theorem step_interval (k m n a b : ℕ) (f : ℕ → ℝ)
    (h : ∀ y, Odd y → (m ≤ tmap y ∧ tmap y < n ↔ a ≤ y ∧ y < b)) :
    (∑ x ∈ Ico m n, rho (k + 1) x * f x) =
    (∑ y ∈ (Ico (2 * m) (2 * n)).filter (fun y => ¬Odd y),
      rho (k + 1) y * (1 / 2 * f (tmap y))) +
    ∑ y ∈ (Ico a b).filter Odd, rho k y * (3 / 2 * f (tmap y)) := by
  rw [← even_bij (fun y => rho (k + 1) y * (1 / 2 * f (tmap y))),
    ← odd_bij (fun y => rho k y * (3 / 2 * f (tmap y))) m n a b h,
    sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he : tmap (2 * x) = x := by unfold tmap; split <;> omega
  rw [rho_step, he]
  by_cases hx : x % 3 = 2
  · rw [ite_eq_left hx, ite_eq_left hx, (back_step hx).2.1]
    ring
  · rw [ite_eq_right hx, ite_eq_right hx]
    ring

end CollatzLocal.Descent
end
