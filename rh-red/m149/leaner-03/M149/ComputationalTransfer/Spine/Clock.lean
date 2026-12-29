import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Find

/-!
The clock inspects indices starting at zero. A test failure freezes the
clock at that index. The executable definition uses only bounded iteration.
-/

set_option autoImplicit false

namespace M149.ComputationalTransfer

def clockStep (P : ℕ → Bool) (x : ℕ) : ℕ :=
  cond (P x) x.succ x

def cap (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => clockStep P (cap P n)

theorem cap_le (P : ℕ → Bool) (t : ℕ) : cap P t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
      rw [cap]
      cases he : P (cap P t) with
      | false => simpa [clockStep, he] using (Nat.le_succ_of_le ih)
      | true => simpa [clockStep, he] using (Nat.succ_le_succ ih)

theorem cap_eq_self_iff (P : ℕ → Bool) (t : ℕ) :
    cap P t = t ↔ ∀ k, k < t → P k = true := by
  induction t with
  | zero => simp [cap]
  | succ t ih =>
      rw [cap]
      constructor
      · intro he
        cases hp : P (cap P t) with
        | false =>
            have hbad : cap P t = t.succ := by simpa [clockStep, hp] using he
            exact ((Nat.ne_of_lt (Nat.lt_succ_of_le (cap_le P t))) hbad).elim
        | true =>
            have ht : cap P t = t := by simpa [clockStep, hp] using he
            intro k hk
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with h | h
            · rw [ht] at hp
              exact (congrArg P h).trans hp
            · exact ih.mp ht k h
      · intro hp
        have ht : cap P t = t := ih.mpr fun k hk => hp k (Nat.lt_succ_of_lt hk)
        rw [ht]
        simp [clockStep, hp t (Nat.lt_succ_self t)]

theorem cap_of_all {P : ℕ → Bool} (h : ∀ k, P k = true) (t : ℕ) : cap P t = t :=
  (cap_eq_self_iff P t).mpr fun k _ => h k

/-- Exact first-failure formula, including a failure at index zero. -/
theorem cap_eq_min_of_first {P : ℕ → Bool} {T : ℕ} (hT : P T = false)
    (hp : ∀ k, k < T → P k = true) (t : ℕ) : cap P t = min t T := by
  induction t with
  | zero => simp [cap]
  | succ t ih =>
      rw [cap, ih]
      by_cases h : t < T
      · rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
        simp [clockStep, hp t h]
      · have hle : T ≤ t := le_of_not_gt h
        rw [min_eq_right hle, min_eq_right (Nat.le_succ_of_le hle)]
        simp [clockStep, hT]

theorem cap_stable {P : ℕ → Bool} (h : ¬ ∀ k, P k = true) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → cap P t = T := by
  have bad : ∃ k, P k ≠ true := not_forall.mp h
  let T := Nat.find bad
  have hne : P T ≠ true := Nat.find_spec bad
  have hT : P T = false := by
    cases he : P T with
    | false => rfl
    | true => exact (hne he).elim
  have hp : ∀ k, k < T → P k = true := by
    intro k hk
    by_contra hn
    exact (not_le_of_gt hk) (Nat.find_min' bad hn)
  exact ⟨T, fun t ht => (cap_eq_min_of_first hT hp t).trans (min_eq_right ht)⟩

/-- Uniform in any encoded parameter, for example a machine and its input. -/
theorem computable_cap₂ {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    (hP : Computable₂ P) : Computable₂ (fun a n => cap (P a) n) := by
  apply Computable₂.mk
  have hs : Computable₂ (fun (p : α × ℕ) (x : ℕ × ℕ) => clockStep (P p.1) x.2) := by
    apply Computable₂.mk
    have hx : Computable (fun z : (α × ℕ) × (ℕ × ℕ) => z.2.2) :=
      Computable.snd.comp Computable.snd
    have ha : Computable (fun z : (α × ℕ) × (ℕ × ℕ) => z.1.1) :=
      Computable.fst.comp Computable.fst
    exact Computable.cond (hP.comp ha hx) (Computable.succ.comp hx) hx
  refine (Computable.nat_rec (f := @Prod.snd α ℕ) (g := fun _ => (0 : ℕ))
    Computable.snd (Computable.const 0) hs).of_eq ?_
  rintro ⟨a, n⟩
  change Nat.rec (motive := fun _ => ℕ) 0 (fun _ x => clockStep (P a) x) n = cap (P a) n
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [cap] using congrArg (clockStep (P a)) ih

theorem computable_cap {P : ℕ → Bool} (hP : Computable P) : Computable (cap P) := by
  have h : Computable₂ (fun (_ : ℕ) k => P k) := by
    apply Computable₂.mk
    exact hP.comp Computable.snd
  exact (computable_cap₂ h).comp (Computable.const 0) Computable.id

end M149.ComputationalTransfer
