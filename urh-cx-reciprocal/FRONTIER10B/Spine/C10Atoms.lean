import FRONTIER10B.Spine.C10Pairing

/-! A rational list of positive atoms certifies the original signed grid.
The number of supplied nodes can be arbitrary for the soundness direction. -/
set_option autoImplicit false
namespace FRONTIER10B.C10

open URHConditional URHConditional.S01Core Finset

def x (i : ℕ) : ℚ := (11 + 2 * (i : ℚ)) / 11

def den (t : ℚ) (i : ℕ) : ℚ := 1 + (x i ^ 2 - 1) * t

def a (t : ℚ) (i : ℕ) : ℚ := 1 / den t i

def κ (t : ℚ) (i : ℕ) : ℚ := x i / den t i

theorem one_le_x (i : ℕ) : 1 ≤ x i := by
  unfold x
  linarith [Nat.cast_nonneg (α := ℚ) i]

theorem den_pos {t : ℚ} (ht : 0 ≤ t) (i : ℕ) : 0 < den t i := by
  have hp : 0 ≤ x i ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ (one_le_x i))
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp ht)

@[simp] theorem κ_zero (t : ℚ) : κ t 0 = 1 := by
  norm_num [κ, den, x]

/-- Identity (10). The two endpoints t=0 and t=1 need no exception. -/
theorem atom_entry {t : ℚ} (ht : 0 ≤ t) (i j : ℕ) :
    entry (κ t) i j =
      2 / 11 * ((1-t) * a t i * a t j + t * κ t i * κ t j) := by
  have hi := (den_pos ht i).ne'
  have hj := (den_pos ht j).ne'
  have h : 0 < 11 + (i : ℚ) + (j : ℚ) := by positivity
  unfold entry κ a
  field_simp
  <;> unfold den x
  <;> ring

variable {m r : ℕ}

private theorem separable (c : ℚ) (f : ℕ → ℚ) (v : Fin m → ℚ) :
    (∑ i, ∑ j, v i * (c * f i.val * f j.val) * v j) =
      c * (∑ i, v i * f i.val)^2 := by
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem atom_squares {t : ℚ} (ht : 0 ≤ t) (v : Fin m → ℚ) :
    pairing (κ t) v = (2 / 11 * (1-t)) * (∑ i, v i * a t i.val)^2 +
      (2 / 11 * t) * (∑ i, v i * κ t i.val)^2 := by
  rw [← separable _ (a t) v, ← separable _ (κ t) v, ← Finset.sum_add_distrib]
  unfold pairing
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [atom_entry ht]
  ring

structure Atoms (r : ℕ) where
  node : Fin r → ℚ
  wt : Fin r → ℚ

def Valid (p : Atoms r) : Prop :=
  ∀ l, 0 ≤ p.node l ∧ p.node l ≤ 1 ∧ 0 ≤ p.wt l

def model (p : Atoms r) (i : ℕ) : ℚ := ∑ l, p.wt l * κ (p.node l) i

theorem model_zero (p : Atoms r) : model p 0 = ∑ l, p.wt l := by
  simp [model]

theorem model_pairing (p : Atoms r) (v : Fin m → ℚ) :
    pairing (model p) v = ∑ l, p.wt l * pairing (κ (p.node l)) v := by
  have he (i j : ℕ) :
      entry (model p) i j = ∑ l, p.wt l * entry (κ (p.node l)) i j := by
    unfold entry model
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have row (i : Fin m) :
      (∑ j, v i * entry (model p) i.val j.val * v j) =
        ∑ l, p.wt l * (∑ j, v i * entry (κ (p.node l)) i.val j.val * v j) := by
    simp_rw [he, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold pairing
  simp_rw [row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]

theorem model_nonneg {p : Atoms r} (hp : Valid p) (v : Fin m → ℚ) :
    0 ≤ pairing (model p) v := by
  rw [model_pairing]
  refine Finset.sum_nonneg fun l _ => mul_nonneg (hp l).2.2 ?_
  rw [atom_squares (hp l).1]
  have h0 := (hp l).1
  have h1 := sub_nonneg.mpr (hp l).2.1
  positivity

/-- Scalar comparisons on an actual list at tolerance τ / m³. -/
def Accept (c : Code) (m : ℕ) (τ : ℚ) (p : Atoms r) : Prop :=
  0 < m ∧ Valid p ∧ ∀ i : Fin m,
    |sample c m i.val - model p i.val| ≤ τ / (m : ℚ)^3

instance (c : Code) (m : ℕ) (τ : ℚ) (p : Atoms r) :
    Decidable (Accept c m τ p) := by
  unfold Accept Valid
  infer_instance

def check (c : Code) (m : ℕ) (τ : ℚ) (p : Atoms r) : Bool :=
  decide (Accept c m τ p)

@[simp] theorem check_iff (c : Code) (m : ℕ) (τ : ℚ) (p : Atoms r) :
    check c m τ p = true ↔ Accept c m τ p := by
  simp [check]

/-- Only the existence statement imposes the m-node cap. -/
def Fit (c : Code) (m : ℕ) : Prop :=
  ∃ r ≤ m, ∃ p : Atoms r, Accept c m 2 p

def Margin (c : Code) (m : ℕ) (b : ℚ) : Prop :=
  ∀ v : Fin m → ℚ, b * ((m : ℚ)⁻¹)^2 * (∑ i, v i ^ 2) ≤ form c m v

theorem margin_of_accept {c : Code} {τ : ℚ} {p : Atoms r} (ht : 0 ≤ τ)
    (hp : Accept c m τ p) : Margin c m (1 - 2*τ/11) := by
  intro v
  have hm : 0 < m := hp.1
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h := comparePairing (sample c m) (model p) (τ / (m : ℚ)^3)
    (by positivity) hp.2.2 v
  have he : 2 * (m : ℚ) * (τ / (m : ℚ)^3 / 11) = 2*τ/11 * ((m : ℚ)⁻¹)^2 := by
    field_simp <;> ring
  rw [he] at h
  unfold form
  rw [separate_diag]
  have hfit := (model_nonneg hp.2.1 v).trans h
  linarith only [hfit]

theorem pass_of_margin {c : Code} {b : ℚ} (hm : 0 < m) (hb : 0 < b)
    (h : Margin c m b) : Pass c m := by
  refine (pass_iff_strict c m).mpr ⟨hm, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ : ∃ i : Fin m, v i ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  have he : 0 < ∑ j, v j ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  have hscale : 0 < ((m : ℚ)⁻¹)^2 := by positivity
  exact (mul_pos (mul_pos hb hscale) he).trans_le (h v)

theorem check_sound {c : Code} {p : Atoms r} (hp : check c m 2 p = true) :
    Margin c m (7/11) ∧ Pass c m := by
  have h := (check_iff c m 2 p).mp hp
  have hm : Margin c m (7/11) := by
    rw [show (7 : ℚ)/11 = 1 - 2*2/11 by norm_num]
    exact margin_of_accept (by norm_num) h
  exact ⟨hm, pass_of_margin h.1 (by norm_num) hm⟩

theorem fit_sound {c : Code} (h : Fit c m) : Margin c m (7/11) ∧ Pass c m := by
  obtain ⟨r, _, p, hp⟩ := h
  exact check_sound ((check_iff c m 2 p).mpr hp)

end FRONTIER10B.C10
