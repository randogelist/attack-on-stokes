import PCD.PCInf

/-!
# 2. Exact theoretical representation

pc_root is the infimum of a finite-probability superlevel set. Once finite FK
strict monotonicity and root existence are supplied, it is the unique solution
of m C_R(p) = Z_R(p) in (0,1). No approximate formula enters this definition.

pc_theo is the unique limit of the diagonal pc_root(d,q,n+2,n+2), when it
converges. The value outside the convergence case is explicitly 0; a theorem
using this definition must prove convergence. It is NOT defined to be pc_inf.
-/

namespace PCD.IntegerFK
noncomputable section
open scoped BigOperators

/-- Both radius and inverse probability resolution grow on this diagonal. -/
def radius (n : ℕ) : ℕ := n + 2
def resolution (n : ℕ) : ℕ := n + 2

def rootSet (d q R m : ℕ) : Set ℝ :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) / m ≤ W d q R p}

def pc_root (d q R m : ℕ) : ℝ := sInf (rootSet d q R m)

def pc_seq (d q n : ℕ) : ℝ :=
  pc_root d q (radius n) (resolution n)

/-- Usual epsilon-N convergence on real sequences. -/
def ConvergesTo (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |a n - L| < ε

theorem converges_unique {a : ℕ → ℝ} {x y : ℝ}
    (hx : ConvergesTo a x) (hy : ConvergesTo a y) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N₁, h₁⟩ := hx (|x - y| / 3) (by positivity)
  obtain ⟨N₂, h₂⟩ := hy (|x - y| / 3) (by positivity)
  have h₁' := h₁ (max N₁ N₂) (le_max_left _ _)
  have h₂' := h₂ (max N₁ N₂) (le_max_right _ _)
  -- Use the two-sided epsilon bounds directly; no triangle-lemma alias.
  obtain ⟨h₁lo, h₁hi⟩ := abs_lt.mp h₁'
  obtain ⟨h₂lo, h₂hi⟩ := abs_lt.mp h₂'
  have hxy : |x - y| < |x - y| := by
    apply abs_lt.mpr
    constructor <;> linarith only [hpos, h₁lo, h₁hi, h₂lo, h₂hi]
  exact (lt_irrefl _) hxy

/-- Selected limit of the actual finite FK sequence, not a renamed threshold. -/
def pc_theo (d q : ℕ) : ℝ := by
  classical
  exact if h : ∃ L : ℝ, ConvergesTo (pc_seq d q) L then Classical.choose h else 0

theorem pc_theo_eq_of_converges {d q : ℕ} {L : ℝ}
    (hL : ConvergesTo (pc_seq d q) L) : pc_theo d q = L := by
  have hex : ∃ x : ℝ, ConvergesTo (pc_seq d q) x := ⟨L, hL⟩
  unfold pc_theo
  rw [dif_pos hex]
  exact converges_unique (Classical.choose_spec hex) hL

/-- Exact probability-coordinate polynomial per configuration. -/
def weightPoly (d q R : ℕ) (A : Config d R) : Polynomial ℤ :=
  Polynomial.C ((q : ℤ) ^ wiredClusterCount A) * Polynomial.X ^ A.card *
    (1 - Polynomial.X) ^ (edgeCount d R - A.card)

def ZPoly (d q R : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ A : Config d R, weightPoly d q R A

def CPoly (d q R : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ A : Config d R, if HitsBoundary A then weightPoly d q R A else 0

/-- F is a polynomial in p, not in odds v: coordinates are not mixed. -/
def rootPoly (d q R m : ℕ) : Polynomial ℤ :=
  Polynomial.C (m : ℤ) * CPoly d q R - ZPoly d q R

/-- The real finite FK weights are evaluations of integer polynomials. -/
theorem weightPoly_eval (d q R : ℕ) (A : Config d R) (p : ℝ) :
    (weightPoly d q R A).eval₂ (Int.castRingHom ℝ) p = weight d q R A p := by
  -- Expand evaluation first, before simplifying the coefficient casts.
  -- In particular, eval₂_pow is supplied explicitly for (1 - X)^n.
  unfold weightPoly weight
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
  simp only [map_pow, map_natCast]

theorem ZPoly_eval (d q R : ℕ) (p : ℝ) :
    (ZPoly d q R).eval₂ (Int.castRingHom ℝ) p = Z d q R p := by
  classical
  simp [ZPoly, Z, Polynomial.eval₂_finsetSum, weightPoly_eval]

theorem CPoly_eval (d q R : ℕ) (p : ℝ) :
    (CPoly d q R).eval₂ (Int.castRingHom ℝ) p = C d q R p := by
  classical
  unfold CPoly C
  rw [Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : HitsBoundary A
  · simp [hA, weightPoly_eval]
  · simp [hA]

theorem rootPoly_eval (d q R m : ℕ) (p : ℝ) :
    (rootPoly d q R m).eval₂ (Int.castRingHom ℝ) p =
      (m : ℝ) * C d q R p - Z d q R p := by
  simp [rootPoly, CPoly_eval, ZPoly_eval]

/-- Abstract quantile/root identification, with the interval domain explicit. -/
theorem pc_root_eq_of_root {d q R m : ℕ}
    (hmono : StrictMonoOn (W d q R) (Set.Icc (0 : ℝ) 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hw : W d q R r = (1 : ℝ) / m) : pc_root d q R m = r := by
  have hmem : r ∈ rootSet d q R m := ⟨⟨hr.1.le, hr.2.le⟩, hw.ge⟩
  have hbounded : BddBelow (rootSet d q R m) := by
    refine ⟨0, ?_⟩
    intro p hp
    exact hp.1.1
  apply le_antisymm
  · exact csInf_le hbounded hmem
  · apply le_csInf ⟨r, hmem⟩
    intro p hp
    by_contra hnot
    have hpr : p < r := lt_of_not_ge hnot
    have hwpr := hmono hp.1 ⟨hr.1.le, hr.2.le⟩ hpr
    rw [hw] at hwpr
    exact (not_lt_of_ge hp.2) hwpr

end
end PCD.IntegerFK
