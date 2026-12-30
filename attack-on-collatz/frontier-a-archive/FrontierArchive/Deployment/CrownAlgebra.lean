import FrontierArchive.Deployment.MatrixWitness

namespace CollatzFiniteWitness

def repeatSymbol (s : Symbol) : Nat → Word
  | 0 => []
  | a + 1 => s :: repeatSymbol s a

theorem repeatSymbol_add (s : Symbol) (a b : Nat) :
    repeatSymbol s (a + b) = repeatSymbol s a ++ repeatSymbol s b := by
  induction a with
  | zero => simp [repeatSymbol]
  | succ a ih =>
    have he : (a + 1) + b = (a + b) + 1 := by omega
    rw [he]
    simp only [repeatSymbol, List.cons_append, ih]

/-- CROWN suffix: a binary-one run followed by b ternary-two digits. -/
def crownWord (p : Word) (a b : Nat) : Word :=
  p ++ repeatSymbol .t a ++ repeatSymbol .two b ++ [.R]

/-- Moving one final prefix digit into the binary run preserves the word. -/
theorem crownWord_prefix_t (p : Word) (a b : Nat) :
    crownWord (p ++ [.t]) a b = crownWord p (a + 1) b := by
  induction p with
  | nil => rfl
  | cons s p ih => exact congrArg (fun w : Word => s :: w) ih

/-- Exact vector comparison plus an accumulated first-coordinate margin. -/
def EvalDrop {d : Nat} (W : Witness d) (x : Vec (d + 1))
    (before after : Word) (margin : Nat) : Prop :=
  (∀ i, W.evalWord after x i ≤ W.evalWord before x i) ∧
    W.evalWord after x 0 + margin ≤ W.evalWord before x 0

theorem evalDrop_refl {d : Nat} (W : Witness d) (x : Vec (d + 1))
    (w : Word) : EvalDrop W x w w 0 := by
  constructor
  · intro i; exact Nat.le_refl _
  · exact Nat.le_refl _

theorem evalDrop_trans {d : Nat} {W : Witness d} {x : Vec (d + 1)}
    {u v w : Word} {a b : Nat}
    (huv : EvalDrop W x u v a) (hvw : EvalDrop W x v w b) :
    EvalDrop W x u w (a + b) := by
  constructor
  · intro i; exact Nat.le_trans (hvw.1 i) (huv.1 i)
  · have ha := huv.2
    have hb := hvw.2
    omega

theorem contextual_rule_weak {d : Nat} (W : Witness d) (h : Check W)
    (r : RuleId) (p q : Word) (x : Vec (d + 1)) :
    ∀ i, W.evalWord (p ++ rhs r ++ q) x i ≤
      W.evalWord (p ++ lhs r ++ q) x i := by
  simp only [W.evalWord_append]
  exact W.evalWord_mono p (local_rule_weak W h r (W.evalWord q x))

theorem contextual_odd_strict {d : Nat} (W : Witness d) (h : Check W)
    (p q : Word) (x : Vec (d + 1)) :
    W.evalWord (p ++ rhs .odd ++ q) x 0 <
      W.evalWord (p ++ lhs .odd ++ q) x 0 := by
  simp only [W.evalWord_append]
  exact W.evalWord_strict h.positive p
    (local_rule_weak W h .odd (W.evalWord q x))
    (local_odd_strict W h (W.evalWord q x))

theorem evalDrop_rule {d : Nat} (W : Witness d) (h : Check W)
    (r : RuleId) (p q : Word) (x : Vec (d + 1)) :
    EvalDrop W x (p ++ lhs r ++ q) (p ++ rhs r ++ q) 0 := by
  constructor
  · exact contextual_rule_weak W h r p q x
  · exact contextual_rule_weak W h r p q x 0

theorem evalDrop_odd {d : Nat} (W : Witness d) (h : Check W)
    (p q : Word) (x : Vec (d + 1)) :
    EvalDrop W x (p ++ lhs .odd ++ q) (p ++ rhs .odd ++ q) 1 := by
  constructor
  · exact contextual_rule_weak W h .odd p q x
  · have hs := contextual_odd_strict W h p q x
    omega

/-- Move one t through a finite two-run, then apply the odd rule once.
The movement uses t2 -> 2t inequalities, never an equality of affine maps. -/
theorem crown_one {d : Nat} (W : Witness d) (h : Check W)
    (p : Word) (b : Nat) (x : Vec (d + 1)) :
    EvalDrop W x (crownWord p 1 b) (crownWord p 0 (b + 1)) 1 := by
  induction b generalizing p with
  | zero =>
    simpa [crownWord, repeatSymbol, lhs, rhs, List.append_assoc] using
      (evalDrop_odd W h p [] x)
  | succ b ih =>
    have hswap : EvalDrop W x (crownWord p 1 (b + 1))
        (crownWord (p ++ [.two]) 1 b) 0 := by
      simpa [crownWord, repeatSymbol, lhs, rhs, List.append_assoc] using
        (evalDrop_rule W h .t2 p (repeatSymbol .two b ++ [.R]) x)
    have hrest := ih (p := p ++ [.two])
    simpa [crownWord, repeatSymbol, List.append_assoc] using
      (evalDrop_trans hswap hrest)

/-- Every CROWN macro is forced by the original finite matrix checker.
There are a odd-rule applications, giving margin a in every vector context. -/
theorem crown_macro {d : Nat} (W : Witness d) (h : Check W)
    (a b : Nat) (p : Word) (x : Vec (d + 1)) :
    EvalDrop W x (crownWord p a b) (crownWord p 0 (a + b)) a := by
  induction a generalizing p with
  | zero =>
    simpa only [Nat.zero_add] using (evalDrop_refl W x (crownWord p 0 b))
  | succ a ih =>
    have hfirst : EvalDrop W x (crownWord p (a + 1) b)
        (crownWord p 1 (a + b)) a := by
      have hi := ih (p := p ++ [.t])
      rw [crownWord_prefix_t p a b, crownWord_prefix_t p 0 (a + b)] at hi
      exact hi
    have hlast := crown_one W h p (a + b) x
    have he : (a + b) + 1 = (a + 1) + b := by omega
    simpa only [he] using (evalDrop_trans hfirst hlast)

theorem crown_macro_weak {d : Nat} (W : Witness d) (h : Check W)
    (a b : Nat) (p : Word) (x : Vec (d + 1)) (i : Fin (d + 1)) :
    W.evalWord (crownWord p 0 (a + b)) x i ≤
      W.evalWord (crownWord p a b) x i :=
  (crown_macro W h a b p x).1 i

theorem crown_macro_margin {d : Nat} (W : Witness d) (h : Check W)
    (a b : Nat) (p : Word) (x : Vec (d + 1)) :
    W.evalWord (crownWord p 0 (a + b)) x 0 + a ≤
      W.evalWord (crownWord p a b) x 0 :=
  (crown_macro W h a b p x).2

theorem evalWord_zero_bias {d : Nat} (W : Witness d) (w : Word)
    (i : Fin (d + 1)) :
    W.evalWord w (fun _ => 0) i = (W.compile w).bias i := by
  rw [← W.eval_compile w (fun _ => 0)]
  change finSum (fun j => (W.compile w).matrix i j * 0) +
    (W.compile w).bias i = (W.compile w).bias i
  simp only [Nat.mul_zero, finSum_zero, Nat.zero_add]

/-- In particular, the compiled macro biases satisfy an exact margin a. -/
theorem crown_macro_bias {d : Nat} (W : Witness d) (h : Check W)
    (a b : Nat) (p : Word) :
    (W.compile (crownWord p 0 (a + b))).bias 0 + a ≤
      (W.compile (crownWord p a b)).bias 0 := by
  have hm := crown_macro_margin W h a b p (fun _ => 0)
  simpa only [evalWord_zero_bias] using hm

end CollatzFiniteWitness
