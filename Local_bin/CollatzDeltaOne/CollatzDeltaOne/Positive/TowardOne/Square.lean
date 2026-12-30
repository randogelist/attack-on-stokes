import CollatzDeltaOne.Positive.Spine.EffectiveJoint

/-!
For fixed h the prefix slices of weights h-i are disjoint. Retaining
their actual cardinalities and offset sums in the energy estimate lets
us sum a linear majorant of the square root before losing any powers
of the word length. Thus order m+2 suffices for order m in the histogram.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.TowardOne.Square
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

private def budget (b j : ℕ) : ℝ :=
  3^48 * (2:ℝ)^b * ((slice b j).card : ℝ) +
    2 * ∑ w ∈ slice b j, (offset w : ℝ)

private def majorant (b j : ℕ) : ℝ :=
  (budget b j + ((2:ℝ)^b)^2) / (2 * (2:ℝ)^b)

private theorem majorant_nonneg (b j : ℕ) : 0 ≤ majorant b j := by
  have hs : 0 ≤ ∑ w ∈ slice b j, (offset w : ℝ) :=
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  unfold majorant budget
  positivity

private theorem slice_energy {a b h j : ℕ}
    (hD : (3:ℝ)^(h+1) ≤ 3^48 * (2:ℝ)^b) :
    (3:ℝ)^(h+1) * (∑ x, pMass a b h j x ^ 2) ≤ (majorant b j)^2 := by
  suffices hh : (3:ℝ)^(h+1) * (∑ x, pMass a b h j x ^ 2) ≤ budget b j by
    refine hh.trans ?_
    unfold majorant
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (budget b j - ((2:ℝ)^b)^2)]
  let S := slice b j
  let f := pMap a b h
  let D : ℕ := 3^(h+1)
  let T (x : Res h) := S.filter fun w => f w = x
  have he (x : Res h) :
      (3:ℝ)^(h+1) * pMass a b h j x ^ 2 ≤
        (3:ℝ)^(h+1) * pMass a b h j x + 2 * ∑ w ∈ T x, (offset w : ℝ) := by
    have inj : Set.InjOn (fun w : Word b => offset w / D) (↑(T x) : Set (Word b)) := by
      intro u hu v hv hd
      change u ∈ T x at hu
      change v ∈ T x at hv
      change offset u / D = offset v / D at hd
      obtain ⟨hu',hu''⟩ := mem_filter.mp hu
      obtain ⟨hv',hv''⟩ := mem_filter.mp hv
      have hc : Nat.Coprime D (2^a) :=
        ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
      have ht : ((2^a * offset u : ℕ) : Res h) = ((2^a * offset v : ℕ) : Res h) := by
        push_cast
        exact hu''.trans hv''.symm
      have hm : offset u % D = offset v % D :=
        Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
          ((ZMod.natCast_eq_natCast_iff _ _ _).mp ht)
      apply offset_injective u v (((mem_slice u).mp hu').trans ((mem_slice v).mp hv').symm)
      calc
        _ = offset u % D + D * (offset u / D) := (Nat.mod_add_div _ _).symm
        _ = offset v % D + D * (offset v / D) := by rw [hm, hd]
        _ = _ := Nat.mod_add_div _ _
    have ht := fiber_energy (D := D) (T x) inj
    have hc : (D:ℝ) = (3:ℝ)^(h+1) := by simp [D]
    rw [hc] at ht
    have hmass : pMass a b h j x = ((T x).card : ℝ) := by
      rw [pMass, massAt_card]
      apply congrArg (fun s : Finset (Word b) => (s.card : ℝ))
      ext w
      simp only [mem_filter, T, S, f]
    rw [hmass]
    exact ht
  have hf : (∑ x, ∑ w ∈ T x, (offset w : ℝ)) = ∑ w ∈ S, (offset w : ℝ) := by
    simp only [T, sum_filter]
    rw [sum_comm]
    simp
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := univ) (fun x _ => he x)) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf]
  have hm : (∑ x, pMass a b h j x) = ((slice b j).card : ℝ) := by
    unfold pMass
    exact massAt_total _ _
  rw [hm]
  unfold budget
  exact add_le_add (mul_le_mul_of_nonneg_right hD (by positivity)) le_rfl

private theorem sum_slices (b h : ℕ) (f : Word b → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (∑ i ∈ range (h+1), ∑ w ∈ slice b (h-i), f w) ≤ ∑ w, f w := by
  simp only [CollatzUniformPrefixBound.slice, sum_filter]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro w _
  by_cases hw : wt w ≤ h
  · rw [sum_eq_single (h - wt w)]
    · exact le_of_eq (if_pos (show wt w = h - (h - wt w) by omega))
    · intro i hi hne
      have := mem_range.mp hi
      exact if_neg (by omega)
    · intro hi
      exact (hi (mem_range.mpr (by omega))).elim
  · have hz : (∑ i ∈ range (h+1), if wt w = h-i then f w else 0) = 0 :=
      sum_eq_zero (fun i _ => if_neg (by omega))
    rw [hz]
    exact hf w

private theorem sum_budget (b h : ℕ) :
    (∑ i ∈ range (h+1), budget b (h-i)) ≤
      (3^48 + (b:ℝ)) * ((2:ℝ)^b)^2 := by
  have hcnt : (∑ i ∈ range (h+1), ((slice b (h-i)).card : ℝ)) ≤ (2:ℝ)^b := by
    simpa [sum_const, nsmul_eq_mul, Word, Fintype.card_fun] using
      sum_slices b h (fun _ => 1) (fun _ => zero_le_one)
  have hoff := sum_slices b h (fun w => (offset w : ℝ)) (fun _ => Nat.cast_nonneg _)
  have h₁ : 2 * (∑ w : Word b, (offset w : ℝ)) ≤ (b:ℝ) * (4:ℝ)^b := by
    have h := offset_moment b
    have hm : 0 ≤ (∑ w : Word b, (offset w : ℝ)) :=
      sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith only [h,hm]
  have hs : (4:ℝ)^b = ((2:ℝ)^b)^2 := by
    rw [← pow_mul (2:ℝ) b 2, Nat.mul_comm b 2, pow_mul (2:ℝ) 2 b]
    norm_num
  rw [hs] at h₁
  unfold budget
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  calc
    _ ≤ 3^48 * (2:ℝ)^b * (2:ℝ)^b + (b:ℝ) * ((2:ℝ)^b)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hcnt (by positivity))
        ((mul_le_mul_of_nonneg_left hoff (by norm_num : (0:ℝ) ≤ 2)).trans h₁)
    _ = _ := by ring

private theorem sum_majorant {a b h : ℕ} (hh : h ≤ a+b) :
    (∑ i ∈ range (h+1), majorant b (h-i)) ≤
      (3^48+1) * ((a:ℝ)+b+1) * (2:ℝ)^b := by
  let U := (a:ℝ)+b+1
  have h1 : 1 ≤ U := by
    unfold U
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have h₂ : 3^48 + (b:ℝ) ≤ (3^48+1)*U := by
    have hle : (b:ℝ) ≤ U := by unfold U; linarith [Nat.cast_nonneg (α := ℝ) a]
    rw [add_mul, one_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h1) hle
  have h₃ : ((h+1:ℕ):ℝ) ≤ (3^48+1)*U := by
    have hle : ((h+1:ℕ):ℝ) ≤ U := by unfold U; exact_mod_cast Nat.succ_le_succ hh
    exact hle.trans (le_mul_of_one_le_left (zero_le_one.trans h1)
      (le_add_of_nonneg_left (by positivity)))
  unfold majorant
  rw [← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ (3^48+1)*U*((2:ℝ)^b)^2 + (3^48+1)*U*((2:ℝ)^b)^2 :=
      add_le_add ((sum_budget b h).trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
    _ = _ := by unfold U; ring

private theorem center {C : ℝ} {a b h i k : ℕ} (hC : 0 ≤ C)
    (hd : (3:ℝ)^(h+1) ≤ 3^48 * (2:ℝ)^b)
    (hf : ∀ z : Res h, z * 3^h ≠ 0 → ((i:ℝ)+1)^k * coeff h z a i (h-i) ≤ C) :
    ((i:ℝ)+1)^k * defect h (layer a b h i) ≤
      3 * majorant b (h-i) * C * (2:ℝ)^a := by
  let R := ((i:ℝ)+1)^k
  have hR : 0 < R := by unfold R; positivity
  have hs (z : Res h) (hz : z * 3^h ≠ 0) :
      ‖cyclicFT (sMass a h i (h-i)) z‖ ≤ C * 2^a / R := by
    rw [le_div_iff₀ hR, mul_comm _ R]
    have hb := hf z hz
    rw [coeff, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
    exact hb
  have he : defect h (layer a b h i) ≤
      3 * (majorant b (h-i)) * (C * 2^a / R) :=
    fourier_energy h (pMass a b h (h-i)) (sMass a h i (h-i))
      (majorant b (h-i)) (C * 2^a / R)
      (slice_energy (a := a) (j := h-i) hd) (majorant_nonneg _ _) (by positivity) hs
  calc
    _ ≤ R * (3 * (majorant b (h-i)) * (C * 2^a / R)) :=
      mul_le_mul_of_nonneg_left he hR.le
    _ = _ := by field_simp <;> ring

private theorem weighted_sum {a b k : ℕ} {S : ℝ}
    (hl : ∀ h ≤ a+b, (∑ i ∈ range (h+1),
      ((a:ℝ)+b+1)^k * defect h (layer a b h i)) ≤ S) :
    ((a:ℝ)+b+1)^k * err (a+b) ≤ ((a:ℝ)+b+1) * S := by
  have he (h : ℕ) :
      (∑ x : Res h, |diff h (fun y => (freq (a+b) h y : ℝ)) x|) ≤
        ∑ i ∈ range (h+1), defect h (layer a b h i) := by
    calc
      _ ≤ ∑ x : Res h, ∑ i ∈ range (h+1), |diff h (layer a b h i) x| := by
        apply sum_le_sum
        intro x _
        simp only [diff, freq_layers, mul_sum, ← sum_sub_distrib]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ range (h+1), defect h (layer a b h i) := by
        unfold defect
        exact sum_comm
  unfold err
  rw [mul_sum]
  calc
    _ ≤ ∑ _h ∈ range (a+b+1), S := by
      refine sum_le_sum ?_
      intro h hh
      refine (mul_le_mul_of_nonneg_left (he h)
        (by positivity : 0 ≤ ((a:ℝ)+b+1)^k)).trans ?_
      rw [mul_sum]
      exact hl h (Nat.le_of_lt_succ (mem_range.mp hh))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private theorem scale_center {a b n i : ℕ} (hat : a+b+1 ≤ 128*(n+1)) (hi : n ≤ i)
    (k : ℕ) :
    ((a:ℝ)+b+1)^k ≤ (128:ℝ)^k * ((i:ℝ)+1)^k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
    (show a+b+1 ≤ 128*(i+1) by omega)) k

private theorem scale_edge {a b n : ℕ} (hat : a+b+1 ≤ 128*(n+1))
    (k : ℕ) {B : ℝ} (hb : ((n:ℝ)+1)^k * (3/4:ℝ)^n ≤ B) :
    ((a:ℝ)+b+1)^k * (3/4:ℝ)^n ≤ (128:ℝ)^k * B := by
  refine (mul_le_mul_of_nonneg_right (scale_center hat (le_refl n) k)
    (by positivity : 0 ≤ (3/4:ℝ)^n)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Use any proved primitive coefficient bound at the required order. -/
theorem joint_sharp_from (m : ℕ) (C : ℝ)
    (hc : 0 ≤ C ∧ ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^(m+2) * coeff h z t i j ≤ C) :
    let A := (128:ℝ)^(m+2) * (4 * geom (m+2) (3/4) + 3*(3^48+1) * C)
    0 ≤ A ∧ ∀ t : ℕ, 1 ≤ t → (t : ℝ)^m * err t ≤ A * (2 : ℝ)^t := by
  dsimp only
  let B := geom (m+2) (3/4)
  obtain ⟨hC,hf⟩ := hc
  obtain ⟨hB,hb⟩ := geom_bound (m+2) (by norm_num : (0:ℝ) < 3/4) (by norm_num)
  change 0 ≤ C at hC
  change 0 ≤ B at hB
  let A := (128:ℝ)^(m+2) * (4*B + 3*(3^48+1)*C)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨hA,?_⟩
  intro t _
  let n := t/128
  let r := t%128
  have hr : r < 128 := Nat.mod_lt _ (by norm_num)
  have ht' : t = 4*n+(124*n+r) := by unfold n r; omega
  suffices hh : ∀ a b : ℕ, a = 4*n → b = 124*n+r →
      ((a+b:ℕ):ℝ)^m * err (a+b) ≤ A * (2:ℝ)^(a+b) by
    rw [ht']
    exact hh _ _ rfl rfl
  intro a b ha hb'
  let U := (a:ℝ)+b+1
  have hu : 0 < U := by unfold U; positivity
  have hs : a+b+1 ≤ 128*(n+1) := by omega
  have hh (h : ℕ) (_ : h ≤ a+b) (i : ℕ) (hi : i ≤ h) :
      U^(m+2) * defect h (layer a b h i) ≤
        (128:ℝ)^(m+2) * (4*B*2^(a+b) + 3*majorant b (h-i)*C*2^a) := by
    by_cases hcase : i < n ∨ 76*n+r < h
    · have hsmall : defect h (layer a b h i) ≤
          4 * ((3/4:ℝ)^n * 2^(a+b)) := by
        rw [ha,hb']
        exact off_center hi hcase
      refine (mul_le_mul_of_nonneg_left hsmall (pow_nonneg hu.le (m+2))).trans ?_
      calc
        _ = 4 * (U^(m+2) * (3/4:ℝ)^n) * 2^(a+b) := by ring
        _ ≤ 4 * ((128:ℝ)^(m+2) * B) * 2^(a+b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (scale_edge hs (m+2) (hb n)) (by norm_num)) (by positivity)
        _ = (128:ℝ)^(m+2) * (4*B*2^(a+b)) := by ring
        _ ≤ _ := by
          have hm := majorant_nonneg b (h-i)
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push Not at hcase
      have hd : (3:ℝ)^(h+1) ≤ 3^48 * (2:ℝ)^b := by
        rw [hb']
        have hc : (3:ℝ)^(r+1) ≤ 3^48 * 2^r := by
          have hm : (3/2:ℝ)^r ≤ (3/2)^127 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          rw [div_pow, div_le_iff₀ (by positivity)] at hm
          rw [pow_succ]
          calc
            _ ≤ ((3/2:ℝ)^127 * 2^r)*3 := mul_le_mul_of_nonneg_right hm (by norm_num)
            _ ≤ _ := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        calc
          _ ≤ (3:ℝ)^(76*n+(r+1)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((3:ℝ)^76)^n * 3^(r+1) := by rw [pow_add, pow_mul]
          _ ≤ ((2:ℝ)^124)^n * (3^48 * 2^r) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) n) hc (by positivity) (by positivity)
          _ = _ := by rw [pow_add (2:ℝ) (124*n),pow_mul (2:ℝ) 124 n]; ring
      have ht₁ := center (a := a) (i := i) (k := m+2) hC hd
        (fun z hz => hf h z hz a i (h-i) (by omega))
      calc
        _ ≤ (128:ℝ)^(m+2) * ((i:ℝ)+1)^(m+2) * defect h (layer a b h i) :=
          mul_le_mul_of_nonneg_right (scale_center hs hcase.1 _)
            (sum_nonneg (fun _ _ => abs_nonneg _))
        _ ≤ (128:ℝ)^(m+2) * (3 * majorant b (h-i) * C * 2^a) := by
          rw [mul_assoc ((128:ℝ)^(m+2)) (((i:ℝ)+1)^(m+2)) (defect h (layer a b h i))]
          exact mul_le_mul_of_nonneg_left ht₁ (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have agg (h : ℕ) (hl : h ≤ a+b) :
      (∑ i ∈ range (h+1), U^(m+2) * defect h (layer a b h i)) ≤
        A * U * (2:ℝ)^(a+b) := by
    refine (sum_le_sum (s := range (h+1))
      (fun i hi => hh h hl i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      ← sum_mul, ← sum_mul, ← mul_sum]
    have hle : ((h+1:ℕ):ℝ) ≤ U := by unfold U; exact_mod_cast Nat.succ_le_succ hl
    have hm : (∑ i ∈ range (h+1), majorant b (h-i)) ≤
        (3^48+1) * U * (2:ℝ)^b := sum_majorant hl
    calc
      _ ≤ (128:ℝ)^(m+2) *
          (U*(4*B*2^(a+b)) + 3*((3^48+1)*U*2^b)*C*2^a) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hle (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm (by norm_num)) hC) (by positivity))) (by positivity)
      _ = _ := by unfold A; rw [pow_add (2:ℝ) a b]; ring
  have hl := weighted_sum (a := a) (b := b) (k := m+2) agg
  have hnn : 0 ≤ err (a+b) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  have hle : ((a+b:ℕ):ℝ) ≤ U := by unfold U; push_cast; linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle m) hnn).trans ?_
  refine le_of_mul_le_mul_left ?_ (pow_pos hu 2)
  change U^(m+2)*err (a+b) ≤ U*(A*U*2^(a+b)) at hl
  calc
    _ = U^(m+2) * err (a+b) := by rw [pow_add U m 2]; ring
    _ ≤ U * (A * U * 2^(a+b)) := hl
    _ = _ := by ring

theorem joint_bound_from (m : ℕ) (C : ℝ)
    (hc : 0 ≤ C ∧ ∀ h : ℕ, ∀ z : Res h, z*3^h ≠ 0 → ∀ t i j : ℕ, i+j=h →
      ((i:ℝ)+1)^(m+2) * coeff h z t i j ≤ C) :
    let A := (128:ℝ)^(m+2) * (4 * geom (m+2) (3/4) + 3*(3^128+1) * C)
    0 ≤ A ∧ ∀ t : ℕ, 1 ≤ t → (t : ℝ)^m * err t ≤ A * (2 : ℝ)^t := by
  dsimp only
  obtain ⟨ha,hb⟩ := joint_sharp_from m C hc
  have he : (128:ℝ)^(m+2) * (4 * geom (m+2) (3/4) + 3*(3^48+1) * C) ≤
      (128:ℝ)^(m+2) * (4 * geom (m+2) (3/4) + 3*(3^128+1) * C) := by
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num) hc.1)) (by positivity)
  exact ⟨ha.trans he,fun t ht => (hb t ht).trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

end CollatzDeltaOne.Positive.TowardOne.Square
end
