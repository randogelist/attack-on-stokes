-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import Level.Five.ClockWord

/-!
# First passage along valid inverse words

The full offset bounds every prefix offset. Since the weight is at most
one plus the offset, the odd sources of all prefixes stay above the lower
threshold. A first visit to that threshold therefore determines the odd
count. With the odd count fixed, the affine identity determines the length.
-/

@[expose] public section
namespace CollatzLocal.Passage

open CollatzPosDens.Level.FixedTime CollatzLocal.Five

private theorem weight_le_offset (v : BWord) : bwt v ≤ 1 + boff v := by
  induction v with
  | nil => simp [boff]
  | cons a v ih =>
    rw [bwt_cons, boff]
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith only [ih]

/-- Cut just after the next odd source when reading the path forward. -/
private theorem split_at_one {w : BWord} {i : ℕ} (hi : i < ones w) :
    ∃ v z : BWord, w = v ++ z ∧ v.getLast? = some true ∧ ones z = i := by
  induction w with
  | nil => simp at hi
  | cons a w ih =>
    by_cases h : i < ones w
    · obtain ⟨v, z, rfl, hv, hz⟩ := ih h
      refine ⟨a :: v, z, rfl, ?_, hz⟩
      cases v with
      | nil => simp at hv
      | cons => rwa [List.getLast?_cons_cons]
    cases a with
    | false =>
      rw [show ones (false :: w) = ones w by simp [ones]] at hi
      exact (h hi).elim
    | true =>
      rw [show ones (true :: w) = ones w + 1 by simp [ones]] at hi
      exact ⟨[true], w, rfl, rfl, by omega⟩

private theorem prefix_high {t b : ℕ} {v z : BWord} (ht : 2 * b + 1 < t)
    (hs : bsrc v t = (clockSrc t v : ℚ)) (ho : boff (v ++ z) ≤ 1) :
    b < clockSrc t v := by
  rw [boff_append] at ho
  have hv : boff v ≤ 1 :=
    (le_add_of_nonneg_right (mul_nonneg (bwt_pos v).le (boff_nonneg z))).trans ho
  have hw : bwt v ≤ 2 := by linarith only [hv, weight_le_offset v]
  have ha := affine_identity v (t : ℚ)
  rw [hs] at ha
  have ht' : 2 * (b : ℚ) + 1 < t := by exact_mod_cast ht
  have h : (b : ℚ) < clockSrc t v := by
    apply (mul_lt_mul_iff_of_pos_left (bwt_pos v)).mp
    linarith only [ht', ha, hv, mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg b)]
  exact_mod_cast h

private theorem iterate_high {t b : ℕ} {w : BWord} (ht : 2 * b + 1 < t)
    (hl : w.getLast? = some true) (hv : BValid (t : ℚ) w) (ho : boff w ≤ 1)
    {i : ℕ} (hi : i < ones w) : b < collatzAccel^[i] (clockSrc t w) := by
  obtain ⟨v, z, rfl, hvlast, rfl⟩ := split_at_one hi
  have ht0 : 0 < t := by omega
  have hvalid : BValid (t : ℚ) v := by
    have hv' : BValid ((t : ℤ) : ℚ) (v ++ z) := by simpa using hv
    simpa using (bvalid_append_iff.mp hv').1
  have hs := clockSrc_eq ht0 hvalid
  have hhigh := prefix_high ht hs ho
  by_cases hz : z = []
  · subst z
    simpa using hhigh
  rw [List.getLast?_append_of_ne_nil v hz] at hl
  have hsrc : bsrc z (clockSrc t v) = (clockSrc t (v ++ z) : ℚ) := by
    rw [← hs, ← bsrc_append, clockSrc_eq ht0 hv]
  rw [collatzAccel_iterate_of_bsrc (odd_of_bsrc ht0 hvlast hs) hl hsrc]
  exact hhigh

/-- An odd inverse source reaches its target without crossing the lower threshold. -/
theorem path_high {t b : ℕ} {w : BWord} (ht : Odd t) (ht0 : 1024 ≤ t)
    (hb : 0 < b) (hbt : 4 * b ≤ t) (hl : w.getLast? = some true)
    (hv : BValid (t : ℚ) w) (ho : (boff w : ℝ) ≤ 1) :
    Odd (clockSrc t w) ∧ collatzAccel^[ones w] (clockSrc t w) = t ∧
    (∀ i < ones w, b < collatzAccel^[i] (clockSrc t w)) ∧
    (bwt w : ℝ) ≤ (t : ℝ) / clockSrc t w ∧
    (clockSrc t w : ℝ) ≤ (t : ℝ) * 2 ^ w.length := by
  have htpos : 0 < t := lt_of_lt_of_le (by decide) ht0
  have hgap : 2 * b + 1 < t := lt_of_lt_of_le (by omega) hbt
  have hs := clockSrc_eq htpos hv
  have hodd := odd_of_bsrc htpos hl hs
  have hsmall : boff w ≤ 1 := by exact_mod_cast ho
  refine ⟨hodd, collatzAccel_iterate_of_bsrc ht hl hs,
    fun _ hi => iterate_high hgap hl hv hsmall hi, ?_⟩
  have ha := affine_identity w (t : ℚ)
  rw [hs] at ha
  have hw : bwt w * (clockSrc t w : ℚ) ≤ t := by linarith only [ha, boff_nonneg w]
  constructor
  · rw [le_div_iff₀ (by exact_mod_cast hodd.pos : (0 : ℝ) < clockSrc t w)]
    exact_mod_cast hw
  · have hpow : (1 : ℚ) ≤ 3 ^ ones w := one_le_pow₀ (by norm_num)
    have h := mul_le_mul_of_nonneg_right hw
      (by positivity : (0 : ℚ) ≤ 2 ^ w.length)
    rw [mul_right_comm, bwt_mul_two_pow] at h
    have hle := (le_mul_of_one_le_left (Nat.cast_nonneg (clockSrc t w)) hpow).trans h
    exact_mod_cast hle

/-- If the path stays above b until time n, an earlier visit to t
would give a hit of b strictly before the first one at time n + r. -/
private theorem time_le {s t b r m n : ℕ} (hr : collatzAccel^[r] t = b)
    (hf : ∀ i < r, b < collatzAccel^[i] t)
    (hm : collatzAccel^[m] s = t) (hn : collatzAccel^[n] s = t)
    (hh : ∀ i < n, b < collatzAccel^[i] s) : n ≤ m := by
  by_contra! hlt
  have hit : collatzAccel^[r + m] s = b := by rw [Function.iterate_add_apply, hm, hr]
  by_cases h : r + m < n
  · exact (hh _ h).ne hit.symm
  rw [show r + m = r + m - n + n by omega, Function.iterate_add_apply, hn] at hit
  exact (hf (r + m - n) (by omega)).ne hit.symm

/-- Each extra bit would halve the weight, whereas the product of the
weight and the source belongs to the interval from t - 1 to t. -/
private theorem length_le {t s : ℕ} {u v : BWord} (ht : 2 < t)
    (hu : bsrc u t = s) (hv : bsrc v t = s) (ho : (boff v : ℝ) ≤ 1)
    (he : ones u = ones v) : v.length ≤ u.length := by
  by_contra! hlt
  have hp : (2 : ℚ) ^ (u.length + 1) ≤ 2 ^ v.length :=
    pow_le_pow_right₀ (by norm_num) hlt
  have hw : 2 * bwt v ≤ bwt u := by
    calc
      2 * bwt v ≤ 2 * ((3 : ℚ) ^ ones v / 2 ^ (u.length + 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hp) (by norm_num)
      _ = bwt u := by rw [bwt, he, pow_succ]; field_simp
  have ha := affine_identity u (t : ℚ)
  have hc := affine_identity v (t : ℚ)
  rw [hu] at ha
  rw [hv] at hc
  have ho' : boff v ≤ 1 := by exact_mod_cast ho
  have ht' : (2 : ℚ) < t := by exact_mod_cast ht
  linarith only [ha, hc, ho', ht', boff_nonneg u,
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg s)]

/-- First passage to b suffices for distinctness, even if t is periodic. -/
theorem path_injective {t b : ℕ} {V : Finset BWord} (ht : Odd t) (ht0 : 1024 ≤ t)
    (hb : 0 < b) (hbt : 4 * b ≤ t)
    (hfirst : ∃ r, collatzAccel^[r] t = b ∧ ∀ i < r, b < collatzAccel^[i] t)
    (hV : ∀ w ∈ V, w.getLast? = some true ∧ BValid (t : ℚ) w ∧ (boff w : ℝ) ≤ 1) :
    Set.InjOn (clockSrc t) (V : Set BWord) := by
  obtain ⟨r, hr, hf⟩ := hfirst
  intro u hu v hv he
  obtain ⟨ul, uv, uo⟩ := hV u hu
  obtain ⟨vl, vv, vo⟩ := hV v hv
  obtain ⟨-, um, uh, -⟩ := path_high ht ht0 hb hbt ul uv uo
  obtain ⟨-, vm, vh, -⟩ := path_high ht ht0 hb hbt vl vv vo
  have us := clockSrc_eq ht.pos uv
  have vs := clockSrc_eq ht.pos vv
  rw [he] at um uh us
  have hc := le_antisymm (time_le hr hf vm um uh) (time_le hr hf um vm vh)
  have ht2 : 2 < t := by omega
  exact eq_of_bsrc_eq ht.pos
    (le_antisymm (length_le ht2 vs us uo hc.symm) (length_le ht2 us vs vo hc)) us vs

end CollatzLocal.Passage
end
