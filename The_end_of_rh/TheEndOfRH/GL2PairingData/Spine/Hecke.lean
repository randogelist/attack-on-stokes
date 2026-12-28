import TheEndOfRH.GL2PairingData.Spine.Flag

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

open GL2Mismatch (Pair Good Row power hecke traceRow traceRow_one tensor_nonneg)
open GrandRHGL12.Arithmetic GL2Improvement.Native
universe u
variable {K : Type u} [Field K] [NumberField K]

/-- The arithmetic comparison can supply actual unramified roots here.
The native row is the trace square at every positive power. -/
theorem hecke_power (D : Pair K) (π : CuspTwo K) (v : Good D.S)
    (a b : ℂ) (hs : hecke π v.val = a + b) (hd : ‖a*b‖ = 1)
    (ht : star (a+b) = a⁻¹ + b⁻¹) (n : ℕ) :
    traceRow π D.S (v,n) = ‖a^(n+1) + b^(n+1)‖^2 := by
  change tensorTrace (hecke π v.val) (n+1) = _
  rw [hs]
  exact tensorTrace_eq_norm a b hd ht (n+1)


/-- The actual adjoint and normalized symmetric-fourth traces in
the two inverse root ratios, with no bound on their moduli. -/
theorem hecke_characters (D : Pair K) (π : CuspTwo K) (v : Good D.S)
    (a b : ℂ) (hs : hecke π v.val = a+b) (hd : ‖a*b‖ = 1)
    (ht : star (a+b) = a⁻¹ + b⁻¹) (n : ℕ) :
    let w := (a / b)^(n+1)
    let z := (b / a)^(n+1)
    let t := traceRow π D.S (v,n)
    (adj t : ℂ) = w + 1 + z ∧
    (fourth t : ℂ) = w^2 + w + 1 + z + z^2 := by
  have hn : a*b ≠ 0 := by
    intro h
    rw [h,norm_zero] at hd
    exact zero_ne_one hd
  have ha := left_ne_zero_of_mul hn
  have hb := right_ne_zero_of_mul hn
  have hu : a / b * (b / a) = 1 := by field_simp
  have hsum : a / b + b / a = ((‖a+b‖^2 - 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_ofNat,satake_ratio a b ha hb ht]
    ring
  have eq (r : ℕ) : (tensorTrace (a+b) r : ℂ) =
      2 + (a/b)^r + (b/a)^r := by
    rw [tensorTrace,Complex.ofReal_add,Complex.ofReal_ofNat,
      ratioTrace_powers _ _ _ hsum hu,add_assoc]
  have e : traceRow π D.S (v,n) = tensorTrace (a+b) (n+1) := by
    change tensorTrace (hecke π v.val) (n+1) = _
    rw [hs]
  have hp : (a/b)^(n+1) * (b/a)^(n+1) = 1 := by rw [← mul_pow,hu,one_pow]
  have h₂ : (tensorTrace (a+b) ((n+1)*2) : ℂ) =
      2 + ((a/b)^(n+1))^2 + ((b/a)^(n+1))^2 := by
    rw [eq, pow_mul, pow_mul]
  have fact := GL2Improvement.BX01 _ _ _ _ hp (eq (n+1)) h₂
  change (adj (traceRow π D.S (v,n)) : ℂ) = (a/b)^(n+1) + 1 + (b/a)^(n+1) ∧
    (fourth (traceRow π D.S (v,n)) : ℂ) = ((a/b)^(n+1))^2 + (a/b)^(n+1) + 1 +
      (b/a)^(n+1) + ((b/a)^(n+1))^2
  rw [e]
  exact ⟨fact.1,fact.2.1⟩

theorem native_left (D : Pair K) (i : Row D.S) : 0 ≤ x D i :=
  tensor_nonneg (hecke D.left i.1.val) (power D.S i)

theorem native_right (D : Pair K) (i : Row D.S) : 0 ≤ y D i :=
  tensor_nonneg (hecke D.right i.1.val) (power D.S i)

/- The two short recurrence identities below follow the proof of
GL2Mismatch.tensor_nonneg. The upper bound is needed only for a
first-power mismatch with coincident fourth traces. -/
private theorem rec_step (b : ℝ) (r : ℕ) :
    ratioTrace b (r + 2) = b * ratioTrace b (r + 1) - ratioTrace b r := by
  rw [ratioTrace]

private theorem rec_conserved (b : ℝ) (r : ℕ) :
    (2 * ratioTrace b (r + 1) - b * ratioTrace b r) ^ 2 +
      (4 - b ^ 2) * ratioTrace b r ^ 2 = 4 * (4 - b ^ 2) := by
  induction r with
  | zero =>
    simp only [ratioTrace]
    ring
  | succ r ih =>
    change (2 * ratioTrace b (r + 2) - b * ratioTrace b (r + 1)) ^ 2 +
      (4 - b ^ 2) * ratioTrace b (r + 1) ^ 2 = 4 * (4 - b ^ 2)
    rw [rec_step b r]
    linear_combination ih

private theorem rec_upper (b : ℝ) (hb : -2 ≤ b) (ht : b < 2) (r : ℕ) :
    ratioTrace b r ≤ 2 := by
  rcases hb.eq_or_lt with he | hb'
  · subst b
    have aux (n : ℕ) :
        -2 ≤ ratioTrace (-2) n ∧ ratioTrace (-2) n ≤ 2 ∧
        ratioTrace (-2) (n + 1) = -ratioTrace (-2) n := by
      induction n with
      | zero => norm_num [ratioTrace]
      | succ n ih =>
        change -2 ≤ ratioTrace (-2) (n + 1) ∧ ratioTrace (-2) (n + 1) ≤ 2 ∧
          ratioTrace (-2) (n + 2) = -ratioTrace (-2) (n + 1)
        rw [rec_step (-2) n, ih.2.2]
        exact ⟨by linarith [ih.2.1], by linarith [ih.1], by ring⟩
    exact (aux r).2.1
  have hp : 0 < 4 - b ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr ht) (show 0 < 2 + b by linarith)]
  have he := rec_conserved b r
  have hs := sq_nonneg (2 * ratioTrace b (r + 1) - b * ratioTrace b r)
  have hu : 0 ≤ 4 - ratioTrace b r ^ 2 := by
    by_contra! h
    linarith only [he,hs,mul_neg_of_pos_of_neg hp h]
  nlinarith only [hu,sq_nonneg (ratioTrace b r - 2)]

private theorem bounded_fourth (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 4) :
    -5 ≤ fourth t ∧ fourth t ≤ 5 := by
  unfold fourth
  constructor
  · nlinarith only [sq_nonneg (2*t-3)]
  · nlinarith only [mul_nonneg hl (sub_nonneg.mpr hu),hu]

private theorem tensor_fourth (a : ℂ) (h : ‖a‖^2 ≤ 3) (r : ℕ) :
    -5 ≤ fourth (tensorTrace a r) ∧ fourth (tensorTrace a r) ≤ 5 := by
  apply bounded_fourth _ (tensor_nonneg _ _)
  have hr := rec_upper (‖a‖^2 - 2) (by linarith [sq_nonneg ‖a‖]) (by linarith) r
  unfold tensorTrace
  linarith

theorem native_gap (D : Pair K) (h : FirstAgree (x D) (y D)) :
    InUnit (smallGap (x D) (y D)) := by
  rintro ⟨v,n⟩
  let a := hecke D.left v.val
  let b := hecke D.right v.val
  have hf : fourth (‖a‖^2) = fourth (‖b‖^2) := by
    simpa only [x,y,traceRow_one] using h v
  change 0 ≤ (fourth (tensorTrace a (n+1)) - fourth (tensorTrace b (n+1)))^2 / 100 ∧
    (fourth (tensorTrace a (n+1)) - fourth (tensorTrace b (n+1)))^2 / 100 ≤ 1
  refine ⟨by positivity,?_⟩
  by_cases e : ‖a‖^2 = ‖b‖^2
  · simp [tensorTrace,e]
  have sum := fourth_sum hf e
  obtain ⟨al,au⟩ := tensor_fourth a (by linarith [sq_nonneg ‖b‖]) (n+1)
  obtain ⟨bl,bu⟩ := tensor_fourth b (by linarith [sq_nonneg ‖a‖]) (n+1)
  let t := fourth (tensorTrace a (n+1)) - fourth (tensorTrace b (n+1))
  have hl : 0 ≤ 10 + t := by dsimp [t]; linarith
  have hu : 0 ≤ 10 - t := by dsimp [t]; linarith
  change t^2 / 100 ≤ 1
  linarith only [mul_nonneg hl hu]

theorem self_obstruction (D : Pair K) (e : D.left = D.right) (s : Prop) :
    ¬ PD (places D) (x D) (y D) s := by
  apply not_PD_of_equal
  unfold x y
  rw [e]

end GL2PairingData
end
