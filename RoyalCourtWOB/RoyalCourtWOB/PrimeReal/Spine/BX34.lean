import RoyalCourtWOB.PrimeReal.Spine.Core

/-!
BX34. A reserve with g visible binary digits admits at most 3^g
signed differences of its visible sums. Test the resulting intervals
on a grid including both endpoints of [0,1].
-/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section

variable {g : ℕ} {T : ℝ}

/-- The intervals are allowed to overlap or to have repeated centers. -/
theorem BX34_grid (center : (Fin g → Fin 3) → ℝ)
    (cover : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ d, |y - center d| ≤ T) :
    1 ≤ 2 * T * 3 ^ g := by
  classical
  by_contra hn
  let N : ℕ := 3 ^ g
  have hN : 0 < (N : ℝ) := by
    dsimp [N]
    positivity
  have hsmall : 2 * T * (N : ℝ) < 1 := by
    simpa [N] using lt_of_not_ge hn
  let point : Fin (N + 1) → ℝ := fun i => (i.val : ℝ) / (N : ℝ)
  have inside (i : Fin (N + 1)) : point i ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ (i.val : ℝ) / (N : ℝ) ∧ (i.val : ℝ) / (N : ℝ) ≤ 1
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hit (i : Fin (N + 1)) : ∃ d, |point i - center d| ≤ T :=
    cover (point i) (inside i)
  choose code hc using hit
  have separate (i j : Fin (N + 1)) (hij : i < j) : code i ≠ code j := by
    intro he
    have hl := (abs_le.mp (hc i)).1
    have hu := (abs_le.mp (hc j)).2
    rw [he] at hl
    have hd : point j - point i ≤ 2 * T := by linarith only [hl, hu]
    change (j.val : ℝ) / (N : ℝ) - (i.val : ℝ) / (N : ℝ) ≤ 2 * T at hd
    rw [← sub_div] at hd
    have hgap : i.val + 1 ≤ j.val := hij
    have hcast : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgap
    linarith only [(div_le_iff₀ hN).mp hd, hsmall, hcast]
  have hinj : Function.Injective code := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (separate i j hij he).elim
    · exact hij
    · exact (separate j i hij he.symm).elim
  have hcard : N + 1 ≤ N := by
    simpa only [Fintype.card_fin, Fintype.card_fun, N] using
      Fintype.card_le_of_injective code hinj
  exact Nat.not_succ_le_self N hcard

def reservePrefix (w : Fin g → ℝ) (u : Fin g → Bool) : ℝ :=
  ∑ i, if u i then w i else 0

def reserveTrit : Bool → Bool → Fin 3
  | false, true => ⟨0, by decide⟩
  | true, false => ⟨2, by decide⟩
  | _, _ => ⟨1, by decide⟩

def tritWeight (a : ℝ) (d : Fin 3) : ℝ :=
  if d.val = 0 then -a else if d.val = 1 then 0 else a

def reserveSigned (w : Fin g → ℝ) (d : Fin g → Fin 3) : ℝ :=
  ∑ i, tritWeight (w i) (d i)

theorem reserveSigned_eq (w : Fin g → ℝ) (u v : Fin g → Bool) :
    reserveSigned w (fun i => reserveTrit (u i) (v i)) =
      reservePrefix w u - reservePrefix w v := by
  have entry (a : ℝ) (s t : Bool) :
      tritWeight a (reserveTrit s t) =
        (if s then a else 0) - (if t then a else 0) := by
    cases s <;> cases t <;> simp [tritWeight, reserveTrit]
  unfold reserveSigned reservePrefix
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => entry (w i) (u i) (v i))

universe u v
variable {A : Type u} {B : Type v}

/-- Each free pattern admits some completion at x. There is no need
to select completions uniformly, or to assume any continuity. -/
theorem BX34_cover (free : A → ℝ) (reserved : B → ℝ) (x : ℝ)
    (w : Fin g → ℝ) (bits : B → Fin g → Bool)
    (complete : ∀ a, ∃ b, free a + reserved b = x)
    (total : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ a b, free a + reserved b = y)
    (tail : ∀ b, reserved b - reservePrefix w (bits b) ∈ Set.Icc (0 : ℝ) T) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ d, |y - (x + reserveSigned w d)| ≤ T := by
  intro y hy
  obtain ⟨a, b, hb⟩ := total y hy
  obtain ⟨c, hc⟩ := complete a
  refine ⟨fun i => reserveTrit (bits b i) (bits c i), ?_⟩
  rw [reserveSigned_eq w (bits b) (bits c), abs_le]
  have hb' := Set.mem_Icc.mp (tail b)
  have hc' := Set.mem_Icc.mp (tail c)
  constructor
  · linarith only [hb, hc, hb'.1, hc'.2]
  · linarith only [hb, hc, hb'.2, hc'.1]

theorem BX34 (free : A → ℝ) (reserved : B → ℝ) (x : ℝ)
    (w : Fin g → ℝ) (bits : B → Fin g → Bool)
    (complete : ∀ a, ∃ b, free a + reserved b = x)
    (total : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ a b, free a + reserved b = y)
    (tail : ∀ b, reserved b - reservePrefix w (bits b) ∈ Set.Icc (0 : ℝ) T) :
    1 ≤ 2 * T * 3 ^ g :=
  BX34_grid (fun d => x + reserveSigned w d)
    (BX34_cover free reserved x w bits complete total tail)

end
end RoyalCourtWOB.PrimeReal
