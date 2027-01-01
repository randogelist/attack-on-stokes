import CollatzDeltaOne.Positive.Spine.Cap

/-!
Pack the same good starts into finer residue classes. The bound
3^94 ≤ 2^149 leaves room for 2p/65 additional ternary digits after
the good-word barrier, including its additive allowance of three.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Narrow
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Fits (p b : ℕ) : Prop := 40000 ≤ p ∧ 65*b ≤ 2*p

theorem Fits.power {p b i : ℕ} (hb : Fits p b) (hi : 5*i ≤ 3*p+15) :
    (3:ℕ)^(i+b) ≤ 2^p := by
  obtain ⟨hp, hsize⟩ := hb
  have he : 149*(i+b) ≤ 94*p := by omega
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (94:ℕ) ≠ 0)).mp
  calc
    _ = ((3:ℕ)^94)^(i+b) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2^149)^(i+b) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm p 94]
      exact Nat.pow_le_pow_right (by decide) he

private theorem pack {p y b : ℕ} (hb : Fits p b) (hy : p*3^40 ≤ y)
    (i v : ℕ) (S : Finset (Word p)) (hs : S ⊆ starts p y)
    (hi : ∀ w ∈ S, wt w = i) (hv : ∀ w ∈ S, point y w % 3^b = v) :
    (S.card:ℝ) * ((3:ℝ)^i / 2^p) ≤ (((min p 50 : ℕ):ℝ)*3^3+1)/3^b := by
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h, card_empty, Nat.cast_zero, zero_mul]
    positivity
  let D := 3^(i+b)
  have hp : D ≤ 2^p := by
    have hl := good_bound (start_good (hs hw))
    rw [hi w hw] at hl
    exact hb.power hl
  let f (z : Word p) := offset z / D
  have inj : Set.InjOn f (↑S : Set (Word p)) := by
    intro u hu v' hv' he
    have hm : point y u ≡ point y v' [MOD 3^b] := (hv u hu).trans (hv v' hv').symm
    have hx : 3^i*point y u ≡ 3^i*point y v' [MOD D] := by
      dsimp [D]
      rw [pow_add]
      exact hm.mul_left' _
    have ha := point_eq hy (hs hu)
    have hc := point_eq hy (hs hv')
    rw [hi u hu] at ha
    rw [hi v' hv'] at hc
    have hz : offset u ≡ offset v' [MOD D] := by
      apply Nat.ModEq.add_right_cancel hx
      rw [← ha, ← hc]
    apply offset_injective u v' ((hi u hu).trans (hi v' hv').symm)
    change offset u / D = offset v' / D at he
    change offset u % D = offset v' % D at hz
    calc
      _ = offset u % D + D * (offset u / D) := (Nat.mod_add_div _ _).symm
      _ = offset v' % D + D * (offset v' / D) := by rw [he,hz]
      _ = _ := Nat.mod_add_div _ _
  let M := min p 50 * 3^3 * 2^p
  have hsub : S.image f ⊆ range (M / D + 1) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (good_offset_bounded (start_good (hs hu)))))
  have hcard := card_le_card hsub
  rw [card_image_of_injOn inj, card_range] at hcard
  have hn : S.card * (3^i * 3^b) ≤ (min p 50 * 3^3+1)*2^p := by
    rw [← pow_add, Nat.add_mul, one_mul]
    refine (Nat.mul_le_mul_right D hcard).trans ?_
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self M D) hp
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact_mod_cast hn

private theorem group_by {α : Type} (S : Finset α) (F : α → ℝ) (g : α → ℕ)
    (n : ℕ) (hg : ∀ w ∈ S, g w < n) :
    (∑ w ∈ S, F w) = ∑ i ∈ range n, ∑ w ∈ S.filter (fun w => g w = i), F w := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  simp [hg w hw]

theorem cap_sum {p y b : ℕ} (hb : Fits p b) (hy : p*3^40 ≤ y)
    (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) (hm : ∀ z, f (z % 3^b) = f z) :
    (∑ w ∈ starts p y, (3:ℝ)^wt w / 2^p * f (point y w)) ≤
      cap p / 3^b * ∑ v ∈ range (3^b), f v := by
  let S := starts p y
  let F (w : Word p) := (3:ℝ)^wt w / 2^p * f (point y w)
  let T (i v : ℕ) := (S.filter fun w => wt w = i).filter fun w => point y w % 3^b = v
  have he : (∑ w ∈ S, F w) =
      ∑ i ∈ range (p+1), ∑ v ∈ range (3^b), ∑ w ∈ T i v, F w := by
    rw [group_by S F wt (p+1) (fun w _ => Nat.lt_succ_of_le (wt_le w))]
    refine sum_congr rfl fun i _ => ?_
    exact group_by _ F (fun w => point y w % 3^b) (3^b) (fun w _ => Nat.mod_lt _ (by positivity))
  change (∑ w ∈ S, F w) ≤ _
  rw [he]
  let a := (((min p 50 : ℕ):ℝ)*3^3+1)/3^b
  calc
    _ ≤ ∑ _i ∈ range (p+1), ∑ v ∈ range (3^b), a * f v := by
      refine sum_le_sum fun i _ => sum_le_sum fun v _ => ?_
      have hs (w) (hw : w ∈ T i v) := mem_filter.mp (mem_filter.mp hw).1
      have hv (w) (hw : w ∈ T i v) := (mem_filter.mp hw).2
      have hn := pack hb hy i v (T i v) (fun w h => (hs w h).1) (fun w h => (hs w h).2) hv
      calc
        _ = ∑ _w ∈ T i v, ((3:ℝ)^i / 2^p) * f v := by
          refine sum_congr rfl fun w hw => ?_
          unfold F
          rw [(hs w hw).2, ← hm (point y w), hv w hw]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hn (hf _)
    _ = _ := by
      rw [← mul_sum, sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
      unfold a cap
      rw [← mul_assoc, ← mul_div_assoc]

#print axioms Fits.power
#print axioms cap_sum

end CollatzDeltaOne.Positive.Windows.Narrow
end
