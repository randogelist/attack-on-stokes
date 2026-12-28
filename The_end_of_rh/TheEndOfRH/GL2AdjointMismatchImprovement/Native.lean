import TheEndOfRH.GL2AdjointMismatch.Spine.Hecke
import TheEndOfRH.GL2AdjointMismatchImprovement.main

/-!
Native specialization for the two Hecke systems in GL2Mismatch.Pair.
The analytic pairing data remain explicit. The native splitting bound
supplies the estimate for discarded powers and higher-degree places.
The finite cuts contain every positive power. The first-power restriction
enters only in the final count. Each omitted place contributes its own norm
to the denominator, even when two such places have equal norms.
-/
set_option autoImplicit false
noncomputable section

namespace GL2Improvement.Native
open GrandRHGL12.Arithmetic GL2Mismatch Filter
open scoped Topology Classical
universe u

variable {K : Type u} [Field K] [NumberField K]

private theorem q_two (v : PrimePlace K) : 2 ≤ q v := by
  have hn : q v ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have ho : q v ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private theorem base_le {p k : ℕ} (hp : 0 < p) (hk : 0 < k) : p ≤ p ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos hp _)

/-- The native finite-fiber bound controls the number of places over each
rational prime. Bounding that prime and the exponent makes each cut finite. -/
private theorem finiteCut (S : Finset (PrimePlace K)) (X : ℝ) :
    Set.Finite {i : Row S | (q i.1.val : ℝ) ^ (i.2 + 1) ≤ X} := by
  obtain ⟨d, p, f, slot, hp, hf, hq, hs⟩ := place_data K
  let T := {i : Row S // (q i.1.val : ℝ) ^ (i.2 + 1) ≤ X}
  have bound (i : T) : q i.val.1.val ^ (i.val.2 + 1) ≤ ⌊X⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    exact i.property
  have hb (i : T) : p i.val.1.val ≤ ⌊X⌋₊ := by
    have h0 : 0 < q i.val.1.val := by have := q_two i.val.1.val; omega
    have h1 : p i.val.1.val ≤ q i.val.1.val := by
      rw [hq]
      exact base_le (hp _).pos (hf _)
    exact h1.trans ((base_le h0 (Nat.succ_pos _)).trans (bound i))
  have hr (i : T) : i.val.2 < ⌊X⌋₊ + 1 := by
    have hh : i.val.2 + 1 < q i.val.1.val ^ (i.val.2 + 1) :=
      Nat.lt_pow_self (q_two i.val.1.val)
    have := bound i
    omega
  let Code := Fin (⌊X⌋₊ + 1) × Fin d × Fin (⌊X⌋₊ + 1)
  let code : T → Code := fun i =>
    (⟨p i.val.1.val, Nat.lt_succ_of_le (hb i)⟩, slot i.val.1.val, ⟨i.val.2, hr i⟩)
  have hinj : Function.Injective code := by
    intro i j h
    have h1 : p i.val.1.val = p j.val.1.val := congrArg (fun z : Code => z.1.val) h
    have h2 : slot i.val.1.val = slot j.val.1.val := congrArg (fun z : Code => z.2.1) h
    have h3 : i.val.2 = j.val.2 := congrArg (fun z : Code => z.2.2.val) h
    have he : i.val.1.val = j.val.1.val := hs (Prod.ext h1 h2)
    exact Subtype.ext (Prod.ext (Subtype.ext he) h3)
  exact Finite.of_injective code hinj

def places (D : Pair K) : Places (Good D.S) where
  q v := GrandRHGL12.Arithmetic.q v.val
  two v := q_two v.val
  cut X := (finiteCut D.S X).toFinset
  mem i t := (finiteCut D.S t).mem_toFinset
  omitted := D.S.toList.map GrandRHGL12.Arithmetic.q

theorem powerBound (D : Pair K) : (places D).PowerBound := by
  obtain ⟨d, p, f, slot, hp, hf, hq, hs⟩ := place_data K
  let S : (places D).Splitting d :=
    { p := fun v => p v.val
      prime := fun v => hp v.val
      degree := fun v => f v.val
      pos := fun v => hf v.val
      norm_eq := fun v => hq v.val
      slot := fun v => slot v.val
      inj := fun _ _ h => Subtype.ext (hs h) }
  exact S.powerBound

theorem keep_true (D : Pair K) (i : Row D.S) :
    (places D).keep true i ↔ ¬ Discard D.S i := by
  change (i.2 = 0 ∧ (true = true → (q i.1.val).Prime)) ↔
    ¬ ¬ (i.2 = 0 ∧ (q i.1.val).Prime)
  simp

theorem keep_mismatch (D : Pair K) (v : Good D.S) :
    ((places D).keep true (v, 0) ∧ D.mismatch v) ↔ D.degreeOneMismatch v := by
  rw [keep_true]
  simp [Discard, GL2Mismatch.Pair.degreeOneMismatch]

def x (D : Pair K) : Row D.S → ℝ := traceRow D.left D.S
def y (D : Pair K) : Row D.S → ℝ := traceRow D.right D.S

private theorem ratio_double (b : ℝ) (r : ℕ) :
    ratioTrace b (r * 2) = ratioTrace b r ^ 2 - 2 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((b : ℂ) ^ 2 - 4)
    (by decide : 0 < (2 : ℕ))
  let w := ((b : ℂ) + c) / 2
  let z := ((b : ℂ) - c) / 2
  have h : w + z = (b : ℂ) := by unfold w z; ring
  have hz : w * z = 1 := by
    unfold w z
    linear_combination -hc / 4
  have hr : w ^ r * z ^ r = 1 := by rw [← mul_pow, hz, one_pow]
  apply Complex.ofReal_injective
  push_cast
  rw [ratioTrace_powers b w z h hz (r * 2), ratioTrace_powers b w z h hz r,
    pow_mul w, pow_mul z]
  linear_combination -2 * hr

private theorem doubled (u : ℂ) (r : ℕ) :
    tensorTrace u (r * 2) = (tensorTrace u r - 2) ^ 2 := by
  unfold tensorTrace
  rw [ratio_double]
  ring

private theorem trace_double (π : CuspTwo K) (S : Finset (PrimePlace K)) (i : Row S) :
    traceRow π S (i.1, i.2 * 2 + 1) = (traceRow π S i - 2) ^ 2 := by
  change tensorTrace (hecke π i.1.val) (i.2 * 2 + 1 + 1) =
    (tensorTrace (hecke π i.1.val) (i.2 + 1) - 2) ^ 2
  rw [show i.2 * 2 + 1 + 1 = (i.2 + 1) * 2 by omega]
  exact doubled _ _

theorem traceLaws (D : Pair K) {s : Prop}
    (A : PairingData (x D) (y D) (places D).mean s) :
    TraceLaws (x D) (y D) s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact tensor_nonneg (hecke D.left i.1.val) (power D.S i)
  · intro i
    exact tensor_nonneg (hecke D.right i.1.val) (power D.S i)
  · intro hs i
    exact congrFun (A.agree .w .z (Or.inr ⟨hs, Or.inl ⟨rfl, rfl⟩⟩)) i
  · intro _ i
    exact ⟨(i.1, i.2 * 2 + 1), trace_double D.left D.S i, trace_double D.right D.S i⟩

def disagreement (D : Pair K) (i : Row D.S) : ℝ := if D.mismatch i.1 then 1 else 0

def direction (π σ : CuspTwo K) (S : Finset (PrimePlace K)) (i : Row S) : ℝ :=
  if ‖hecke σ i.1.val‖ < ‖hecke π i.1.val‖ then 1 else 0

private theorem norm_sq_strict {u v : ℂ} (h : ‖u‖ < ‖v‖) : ‖u‖ ^ 2 < ‖v‖ ^ 2 := by
  have ht : 0 < ‖u‖ + ‖v‖ := by linarith [norm_nonneg u]
  nlinarith [mul_pos (sub_pos.mpr h) ht]

theorem mismatch_first (D : Pair K) (v : Good D.S) :
    disc (x D) (y D) (v, 0) = disagreement D (v, 0) := by
  unfold disc GL2Improvement.mismatch x y
  rw [traceRow_one, traceRow_one]
  change _ = if D.mismatch v then (1 : ℝ) else 0
  rcases lt_trichotomy ‖hecke D.left v.val‖ ‖hecke D.right v.val‖ with h | h | h
  · rw [if_neg (norm_sq_strict h).ne, if_pos (show D.mismatch v from h.ne)]
  · have hm : ¬ D.mismatch v := fun h' => h' h
    rw [if_neg hm, h, if_pos rfl]
  · rw [if_neg (norm_sq_strict h).ne', if_pos (show D.mismatch v from h.ne')]

theorem lead_first (π σ : CuspTwo K) (S : Finset (PrimePlace K)) (v : Good S) :
    lead (traceRow π S) (traceRow σ S) (v, 0) = direction π σ S (v, 0) := by
  unfold lead greater
  rw [traceRow_one, traceRow_one]
  change _ = if ‖hecke σ v.val‖ < ‖hecke π v.val‖ then (1 : ℝ) else 0
  rcases lt_trichotomy ‖hecke σ v.val‖ ‖hecke π v.val‖ with h | h | h
  · rw [if_pos (norm_sq_strict h), if_pos h]
  · simp [h]
  · rw [if_neg (norm_sq_strict h).not_gt, if_neg h.not_gt]

private theorem prop_first (D : Pair K) {f g : Row D.S → ℝ}
    (h : ∀ v : Good D.S, f (v, 0) = g (v, 0)) (d : Bool) (a b : ℝ) :
    (places D).proportion d a b f = (places D).proportion d a b g := by
  funext X
  unfold Places.proportion
  apply congrArg (fun u : ℝ => u / (places D).total a b X)
  unfold Places.count
  apply Finset.sum_congr rfl
  rintro ⟨v,n⟩ _
  by_cases he : (places D).keep d (v,n)
  · have hn : n = 0 := he.1
    rw [if_pos he, if_pos he, hn, h]
  · rw [if_neg he, if_neg he]

/-- With d = true the numerator counts degree-one places. With d = false it
counts all good places. The denominator counts all prime ideals in (aX,bX]. -/
theorem natural (D : Pair K) {s : Prop}
    (A : PairingData (x D) (y D) (places D).mean s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (d : Bool) :
    Conclusion atTop s
      ((places D).proportion d a b (disagreement D))
      ((places D).proportion d a b (direction D.left D.right D.S))
      ((places D).proportion d a b (direction D.right D.left D.S)) := by
  rw [← prop_first D (f := disc (x D) (y D)) (g := disagreement D) (mismatch_first D) d a b,
      ← prop_first D (f := lead (x D) (y D)) (g := direction D.left D.right D.S)
        (lead_first D.left D.right D.S) d a b,
      ← prop_first D (f := lead (y D) (x D)) (g := direction D.right D.left D.S)
        (lead_first D.right D.left D.S) d a b]
  exact BX07 (places D) (traceLaws D A) A (powerBound D) ha hab d

end GL2Improvement.Native
end
