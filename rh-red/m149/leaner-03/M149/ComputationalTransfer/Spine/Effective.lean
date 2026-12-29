import M149.ComputationalTransfer.Spine.Products
import Mathlib.Computability.Partrec

/-!
The actual integer comparison is computable, uniformly in a computable family
of Boolean streams. This argument uses no real-number computation.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace M149.ComputationalTransfer

private theorem pr_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Bounded trial division. The zero divisor is handled by the mod identity. -/
private theorem pr_prime : PrimrecPred Nat.Prime := by
  have hd : PrimrecPred (fun z : ℕ × ℕ => z.1 ∣ z.2) := by
    refine (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst)
      (Primrec.const 0)).of_eq ?_
    intro z
    exact Nat.dvd_iff_mod_eq_zero.symm
  have hrel : PrimrecRel (fun d n : ℕ => d ∣ n → d = 1) := by
    change PrimrecPred (fun z : ℕ × ℕ => z.1 ∣ z.2 → z.1 = 1)
    have h1 : PrimrecPred (fun z : ℕ × ℕ => z.1 = 1) :=
      Primrec.eq.comp Primrec.fst (Primrec.const 1)
    exact (hd.not.or h1).of_eq fun _ => Decidable.imp_iff_not_or.symm
  have hlo : PrimrecPred (fun n : ℕ => 2 ≤ n) :=
    Primrec.nat_le.comp (Primrec.const 2) Primrec.id
  have hall : PrimrecPred (fun n : ℕ => ∀ d < n, d ∣ n → d = 1) :=
    hrel.forall_lt.comp Primrec.id Primrec.id
  exact (hlo.and hall).of_eq fun _ => Nat.prime_def_lt.symm

private def productTerm (a : ℕ × ℕ) (j : ℕ) : ℕ :=
  if Nat.Prime (a.1*j+1) then (a.1*j+1)^(a.2-j) else 1

private theorem pr_term : Primrec₂ productTerm := by
  apply Primrec₂.mk
  have hp : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1 * z.2 + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd) (Primrec.const 1)
  have he : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.2 - z.2) :=
    Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.ite (pr_prime.comp hp) (pr_pow.comp hp he) (Primrec.const 1)

private def partialProduct (a : ℕ × ℕ) (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun j acc => acc * productTerm a j) r

private theorem pr_partialProduct : Primrec₂ partialProduct := by
  have hs : Primrec₂ (fun (a : ℕ × ℕ) (z : ℕ × ℕ) => z.2 * productTerm a z.1) := by
    apply Primrec₂.mk
    exact Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (pr_term.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  exact Primrec.nat_rec (Primrec.const 1) hs

private theorem partialProduct_eq (a : ℕ × ℕ) (r : ℕ) :
    partialProduct a r = ∏ j ∈ Finset.range r, productTerm a j := by
  induction r with
  | zero => simp [partialProduct]
  | succ r ih =>
    change partialProduct a r * productTerm a r = _
    rw [Finset.prod_range_succ, ih]

private theorem U_eq_partial (q t : ℕ) : U q t = partialProduct (q,t) (t+1) := by
  rw [partialProduct_eq, M149.U, Finset.prod_filter]
  change (∏ j ∈ Finset.Icc 1 t, productTerm (q,t) j) = ∏ j ∈ Finset.range (t+1), productTerm (q,t) j
  apply Finset.prod_subset
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  · intro j hj hnot
    simp only [Finset.mem_range, Finset.mem_Icc] at hj hnot
    have hz : j = 0 := by omega
    simp [hz, productTerm]

/-- Primitive recursiveness of the project's function, including q = 0 or t = 0. -/
theorem primrec_U : Primrec₂ M149.U := by
  apply Primrec₂.mk
  have hr : Primrec (fun a : ℕ × ℕ => a.2 + 1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  exact (pr_partialProduct.comp Primrec.id hr).of_eq fun a => (U_eq_partial a.1 a.2).symm

/-- Both operands before comparison, with the parameter left as an input. -/
theorem computable_operands {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    (hP : Computable₂ P) :
    Computable (fun z : α × (ℕ × ℕ) =>
      (A z.2.1 z.2.2, cappedB (P z.1) z.2.1 z.2.2)) := by
  have hq : Computable (fun z : α × (ℕ × ℕ) => z.2.1) :=
    Computable.fst.comp Computable.snd
  have hn : Computable (fun z : α × (ℕ × ℕ) => z.2.2) :=
    Computable.snd.comp Computable.snd
  have ha : Computable (fun z : α × (ℕ × ℕ) => A z.2.1 z.2.2) :=
    primrec_U.to_comp.comp hq (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (pr_pow.to_comp.comp hn (Computable.const 2)))
  have ht := Primrec.nat_mul.to_comp.comp hn (Primrec.nat_add.to_comp.comp hn hq)
  have hc := (computable_cap₂ hP).comp Computable.fst ht
  exact ha.pair (pr_pow.to_comp.comp (primrec_U.to_comp.comp hq hc) (Computable.const 4))

theorem computable_test_family {α : Type*} [Primcodable α] {P : α → ℕ → Bool}
    (hP : Computable₂ P) :
    Computable (fun z : α × (ℕ × ℕ) => test (P z.1) z.2.1 z.2.2) := by
  have h := computable_operands hP
  exact Primrec.nat_le.decide.to_comp.comp (Computable.fst.comp h) (Computable.snd.comp h)

/-- Specialize an arbitrary uniform test before instantiating the arithmetic.
The only computation in this conversion is projection from a padded pair. -/
private theorem specialize_uniform_test
    (F : (ℕ → Bool) → ℕ → ℕ → Bool)
    (hUniform : ∀ Q : ℕ → ℕ → Bool, Computable₂ Q →
      Computable (fun z : ℕ × (ℕ × ℕ) => F (Q z.1) z.2.1 z.2.2))
    (P : ℕ → Bool) (hP : Computable P) : Computable₂ (F P) := by
  have hQ : Computable₂ (fun (_ : ℕ) => P) := by
    apply Computable₂.mk
    exact hP.comp Computable.snd
  have pad : Computable (fun z : ℕ × ℕ => ((0 : ℕ), z)) :=
    (Computable.const 0).pair Computable.id
  exact Computable₂.mk (f := F P) ((hUniform (fun _ => P) hQ).comp pad)

theorem computable_test {P : ℕ → Bool} (hP : Computable P) : Computable₂ (test P) :=
  specialize_uniform_test test
    (fun Q hQ => computable_test_family (P := Q) hQ) P hP

end M149.ComputationalTransfer
