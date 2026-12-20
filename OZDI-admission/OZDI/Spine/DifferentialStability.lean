import Mathlib

namespace OZDI

-- Abstract propagation only; no native differential stability is assumed proved.
theorem iterate_eval_zero {A B : Type*} [Zero B]
    (D : A → A) (ev : A → B)
    (stable : ∀ p, ev p = 0 → ev (D p) = 0)
    (p : A) (hp : ev p = 0) :
    ∀ n : ℕ, ev ((D^[n]) p) = 0 := by
  intro n
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact stable _ ih

end OZDI
