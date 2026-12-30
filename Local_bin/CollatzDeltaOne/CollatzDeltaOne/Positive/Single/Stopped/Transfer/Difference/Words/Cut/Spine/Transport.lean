import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.RowsAt

/-!
Each outer word passing the rank s test has a unique residual
class modulo 3^q. The remaining D bits multiply this class by 2^D.
The transport formula evaluates a test function at that class.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem lift_word {ℓ s y : ℕ} (q : ℕ) {w : Word ℓ} (h : OnClass s y w) :
    ∃! z : Fin (3^q), offset w + 3^s * z.val ≡ 2^ℓ * y [MOD 3^(s+q)] :=
  outer_lift (q := q) (show 2^ℓ * y ≡ offset w [MOD 3^s] from h)

/-- The value on words failing the outer congruence is immaterial. -/
def endpoint (s q y : ℕ) {ℓ : ℕ} (w : Word ℓ) : Fin (3^q) :=
  if h : OnClass s y w then Classical.choose (lift_word q h).exists else 0

theorem endpoint_spec {ℓ s y : ℕ} (q : ℕ) {w : Word ℓ} (h : OnClass s y w) :
    offset w + 3^s * (endpoint s q y w).val ≡ 2^ℓ * y [MOD 3^(s+q)] := by
  rw [endpoint,dif_pos h]
  exact Classical.choose_spec (lift_word q h).exists

private theorem endpoint_eq {ℓ s q y : ℕ} {w : Word ℓ} {z : Fin (3^q)}
    (hz : offset w + 3^s * z.val ≡ 2^ℓ * y [MOD 3^(s+q)]) :
    endpoint s q y w = z := by
  have hd : (3:ℕ)^s ∣ 3^(s+q) := pow_dvd_pow _ (Nat.le_add_right _ _)
  have hc : OnClass s y w := by
    have hh := (hz.of_dvd hd).symm
    rw [Nat.modEq_add_modulus_mul_iff] at hh
    exact hh
  exact (lift_word q hc).unique (endpoint_spec q hc) hz

theorem transport {ℓ s q y D : ℕ} (keep : Word ℓ → Prop) (p : Fin (3^q) → ℝ) :
    residueMean (fun z => outerWeight s q y keep (fun _ => 1)
      ((phasePerm q D).symm z) * p z) =
    ((3:ℝ)^s / 2^ℓ) * ∑ w : Word ℓ,
      if PairSafe w ∧ wt w = s ∧ keep w ∧ OnClass s y w
      then p (phasePerm q D (endpoint s q y w)) else 0 := by
  let f (w : Word ℓ) := p (phasePerm q D (endpoint s q y w))
  have h (z : Fin (3^q)) :
      outerWeight s q y keep (fun _ => 1) z * p (phasePerm q D z) =
        outerWeight s q y keep f z := by
    unfold outerWeight
    rw [mul_assoc, sum_mul]
    refine congrArg (fun x : ℝ => ((3:ℝ)^(s+q) / 2^ℓ) * x) ?_
    refine sum_congr rfl fun w hw => ?_
    have hz : offset w + 3^s * z.val ≡ 2^ℓ * y [MOD 3^(s+q)] :=
      (mem_filter.mp hw).2.2.2.2
    unfold f
    rw [one_mul, endpoint_eq (w := w) (z := z) hz]
  calc
    _ = residueMean (outerWeight s q y keep f) := by
      unfold residueMean
      refine congrArg (fun x : ℝ => x / ((3^q:ℕ):ℝ)) ?_
      refine Fintype.sum_equiv (phasePerm q D).symm _ _ ?_
      intro z
      have hh := h ((phasePerm q D).symm z)
      rw [Equiv.apply_symm_apply] at hh
      exact hh
    _ = _ := by simp only [outer_mean,sum_filter,f]

theorem endpoint_matches {ℓ s q y D : ℕ} {w : Word ℓ} (h : OnClass s y w)
    {j : ℕ} (hj : j ≤ q) (x : ℕ) :
    x % (3^j) = (phasePerm q D (endpoint s q y w)).val % (3^j) ↔
      2^(ℓ+D) * y ≡ 2^D * offset w + 3^s * x [MOD 3^(s+j)] := by
  let z := endpoint s q y w
  have hv : (phasePerm q D z).val % (3^j) = (2^D * z.val) % (3^j) := by
    change ((2^D * z.val) % (3^q)) % (3^j) = _
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hj)
  have hd : (3:ℕ)^(s+j) ∣ 3^(s+q) := pow_dvd_pow 3 (Nat.add_le_add (Nat.le_refl s) hj)
  have hh : 2^(ℓ+D) * y ≡ 2^D * offset w + 3^s * (2^D * z.val) [MOD 3^(s+j)] := by
    have hu := ((endpoint_spec q h).symm.of_dvd hd).mul_left (2^D)
    rw [← Nat.mul_assoc (2^D) (2^ℓ),← pow_add (2:ℕ) D ℓ,Nat.add_comm D ℓ,
      Nat.mul_add,Nat.mul_left_comm (2^D) (3^s)] at hu
    exact hu
  change x % (3^j) = (phasePerm q D z).val % (3^j) ↔ _
  rw [hv]
  change x ≡ 2^D * z.val [MOD 3^j] ↔ _
  constructor
  · intro hx
    refine hh.trans ?_
    rw [pow_add (3:ℕ) s j]
    exact (hx.symm.mul_left' (3^s)).add_left _
  · intro hx
    have hm := Nat.ModEq.add_left_cancel' _ (hx.symm.trans hh)
    rw [pow_add (3:ℕ) s j] at hm
    exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^s ≠ 0) hm

#print axioms transport
#print axioms endpoint_matches
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
