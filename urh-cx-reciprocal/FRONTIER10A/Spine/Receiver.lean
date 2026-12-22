import FRONTIER10A.Spine.Atoms
import FRONTIER10A.Spine.Gap

/-! No assumption on the unseen coefficients is needed for the same-size pass. -/
set_option autoImplicit false
namespace URHConditional.FRONTIER10A

open S01Core

theorem fit_margin {c : Code} {m : ℕ} {xs : List Atom} (h : Fit c m xs)
    (v : Fin m → ℚ) :
    7 / (11 * (m : ℚ)^2) * (∑ i : Fin m, (v i)^2) ≤ form c m v := by
  obtain ⟨hm, _, had, he⟩ := h
  have hn := energy_nonneg v xs had
  have bound := form_margin c m hm (signal xs) he v
  exact le_trans (le_add_of_nonneg_left hn) bound

theorem squares_pos {m : ℕ} (v : Fin m → ℚ) (hv : v ≠ 0) :
    0 < ∑ j : Fin m, (v j)^2 := by
  have some_ne : ∃ i : Fin m, v i ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  obtain ⟨i, hi⟩ := some_ne
  exact Finset.sum_pos' (fun j _ => sq_nonneg (v j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

theorem pass_of_fit {c : Code} {m : ℕ} {xs : List Atom}
    (h : Fit c m xs) : Pass c m := by
  have hm : 0 < m := h.1
  refine (pass_iff_strict c m).mpr ⟨hm, ?_⟩
  intro v hv
  have mp : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have pos' : 0 < 7 / (11 * (m : ℚ)^2) := by positivity
  exact lt_of_lt_of_le (mul_pos pos' (squares_pos v hv)) (fit_margin h v)

theorem pass_of_check {c : Code} {m : ℕ} {xs : List Atom}
    (h : check c m xs = true) : Pass c m :=
  pass_of_fit ((check_iff c m xs).mp h)

/-- The only unbounded arithmetic input for this route. Includes index zero. -/
def CofinalFit (C : ℕ → Code) : Prop :=
  ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ ∃ xs : List Atom, Fit (C r) m xs

/-- A producer carries data at every threshold. Its existence is open. -/
structure Producer (C : ℕ → Code) where
  size : ℕ → ℕ → ℕ
  atoms : ℕ → ℕ → List Atom
  large : ∀ r M, M ≤ size r M
  accepted : ∀ r M, check (C r) (size r M) (atoms r M) = true

theorem Producer.cofinal {C : ℕ → Code} (p : Producer C) : CofinalFit C := by
  intro r M
  exact ⟨p.size r M, p.large r M, p.atoms r M,
    (check_iff _ _ _).mp (p.accepted r M)⟩

end URHConditional.FRONTIER10A
