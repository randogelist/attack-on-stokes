import FrontierArchive.Deployment.MatrixWitness

namespace CollatzFiniteWitness

/- Computable maxima over finite coordinate sets and the seven symbols. -/
def finMax : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (f 0) (finMax (fun i : Fin n => f i.succ))

theorem le_finMax : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n),
    f i ≤ finMax f := by
  intro n
  induction n with
  | zero => intro f i; exact Fin.elim0 i
  | succ n ih =>
    intro f i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih (fun k : Fin n => f k.succ) j)
        (Nat.le_max_right _ _)

def listMax {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => max (f a) (listMax l f)

theorem le_listMax {α : Type} (l : List α) (f : α → Nat)
    (a : α) (ha : a ∈ l) : f a ≤ listMax l f := by
  revert ha
  induction l with
  | nil => intro ha; cases ha
  | cons b l ih =>
    intro ha
    have hm : a = b ∨ a ∈ l := by
      simpa only [List.mem_cons] using ha
    cases hm with
    | inl he =>
      subst a
      exact Nat.le_max_left _ _
    | inr ht =>
      exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

/-- Uniform finite bound for one symbol's row sums and bias coordinates. -/
def symbolScale {d : Nat} (W : Witness d) (s : Symbol) : Nat :=
  max (finMax (fun i => finSum (fun j => W.matrix s i j)))
    (finMax (W.bias s))

/-- A computable positive integer obtained solely from the witness entries. -/
def coefficientScale {d : Nat} (W : Witness d) : Nat :=
  listMax allSymbols (symbolScale W) + 1

theorem coefficientScale_pos {d : Nat} (W : Witness d) :
    1 ≤ coefficientScale W := by
  unfold coefficientScale
  omega

theorem rowSum_le_scale {d : Nat} (W : Witness d) (s : Symbol)
    (i : Fin (d + 1)) :
    finSum (fun j => W.matrix s i j) ≤ coefficientScale W := by
  have hrow := le_finMax (fun k => finSum (fun j => W.matrix s k j)) i
  have hsym : finSum (fun j => W.matrix s i j) ≤ symbolScale W s :=
    Nat.le_trans hrow (Nat.le_max_left _ _)
  have hglobal := le_listMax allSymbols (symbolScale W) s (mem_allSymbols s)
  unfold coefficientScale
  omega

theorem bias_le_scale {d : Nat} (W : Witness d) (s : Symbol)
    (i : Fin (d + 1)) : W.bias s i ≤ coefficientScale W := by
  have hcoord := le_finMax (W.bias s) i
  have hsym : W.bias s i ≤ symbolScale W s :=
    Nat.le_trans hcoord (Nat.le_max_right _ _)
  have hglobal := le_listMax allSymbols (symbolScale W) s (mem_allSymbols s)
  unfold coefficientScale
  omega

/-- A finite scalar recurrence bounding all word interpretations of length k. -/
def envelope {d : Nat} (W : Witness d) : Nat → Nat
  | 0 => 0
  | k + 1 => coefficientScale W * (envelope W k + 1)

theorem envelope_zero {d : Nat} (W : Witness d) : envelope W 0 = 0 := rfl

theorem envelope_succ {d : Nat} (W : Witness d) (k : Nat) :
    envelope W (k + 1) = coefficientScale W * (envelope W k + 1) := rfl

theorem envelope_grows {d : Nat} (W : Witness d) (k : Nat) :
    envelope W k + 1 ≤ envelope W (k + 1) := by
  have h := Nat.mul_le_mul_right (envelope W k + 1) (coefficientScale_pos W)
  rw [Nat.one_mul] at h
  exact h

theorem envelope_step {d : Nat} (W : Witness d) (k : Nat) :
    envelope W k ≤ envelope W (k + 1) := by
  have h := envelope_grows W k
  omega

theorem envelope_mono {d : Nat} (W : Witness d) {a b : Nat} (h : a ≤ b) :
    envelope W a ≤ envelope W b := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact Nat.le_trans (ih (a := a) hab) (envelope_step W b)
    · have ha : a = b + 1 := by omega
      subst a
      exact Nat.le_refl _

theorem symbol_coordinate_bound {d : Nat} (W : Witness d) (s : Symbol)
    (x : Vec (d + 1)) (u : Nat) (hx : ∀ j, x j ≤ u)
    (i : Fin (d + 1)) :
    (W.affine s).eval x i ≤ coefficientScale W * (u + 1) := by
  have hsum : finSum (fun j => W.matrix s i j * x j) ≤
      finSum (fun j => W.matrix s i j * u) := by
    apply finSum_le
    intro j
    exact Nat.mul_le_mul_left (W.matrix s i j) (hx j)
  rw [finSum_mul_right] at hsum
  change finSum (fun j => W.matrix s i j * x j) ≤
    finSum (fun j => W.matrix s i j) * u at hsum
  have hrow := Nat.mul_le_mul_right u (rowSum_le_scale W s i)
  have hlinear : finSum (fun j => W.matrix s i j * x j) ≤
      coefficientScale W * u := Nat.le_trans hsum hrow
  have hb := bias_le_scale W s i
  change finSum (fun j => W.matrix s i j * x j) + W.bias s i ≤
    coefficientScale W * (u + 1)
  calc
    finSum (fun j => W.matrix s i j * x j) + W.bias s i
        ≤ coefficientScale W * u + coefficientScale W :=
      Nat.add_le_add hlinear hb
    _ = coefficientScale W * (u + 1) := by
      rw [Nat.mul_add, Nat.mul_one]

theorem word_coordinate_bound {d : Nat} (W : Witness d) (w : Word)
    (i : Fin (d + 1)) :
    W.evalWord w (fun _ => 0) i ≤ envelope W w.length := by
  induction w generalizing i with
  | nil => exact Nat.le_refl 0
  | cons s w ih =>
    change (W.affine s).eval (W.evalWord w (fun _ => 0)) i ≤
      coefficientScale W * (envelope W w.length + 1)
    exact symbol_coordinate_bound W s (W.evalWord w (fun _ => 0))
      (envelope W w.length) (fun j => ih (i := j)) i

theorem word_rank_bound {d : Nat} (W : Witness d) (w : Word) :
    W.evalWord w (fun _ => 0) 0 ≤ envelope W w.length :=
  word_coordinate_bound W w 0

theorem word_rank_bound_of_length_le {d : Nat} (W : Witness d) (w : Word)
    {k : Nat} (hk : w.length ≤ k) :
    W.evalWord w (fun _ => 0) 0 ≤ envelope W k :=
  Nat.le_trans (word_rank_bound W w) (envelope_mono W hk)

end CollatzFiniteWitness
