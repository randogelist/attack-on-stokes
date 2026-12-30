import CollatzDeltaOne.Prefix

/-!
Finite averages for the signed one-step discrepancy.  The normalization
uses the full ternary period, including residue zero.  The estimates work
unchanged if one averages over any larger ternary period.
-/
noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def cylMean (q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ y ∈ range (3^q), f y) / (3 : ℝ)^q

def jointStep (n y : ℕ) : ℝ :=
  ∑ h ∈ range (n+1), (3 : ℝ)^h / 2^(n+1) *
    diff h (fun v => (freq n h v : ℝ)) ((2 : Res h)^n * y - 2*3^h)

private theorem sum_blocks {d : ℕ} (f : ℕ → ℝ)
    (hp : ∀ a i : ℕ, f (a*d+i) = f i) (k : ℕ) :
    (∑ y ∈ range (k*d), f y) = (k : ℝ) * ∑ y ∈ range d, f y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    exact congrArg (fun z : ℝ => (k : ℝ) * (∑ y ∈ range d, f y) + z)
      (sum_congr rfl fun i _ => hp k i)

private theorem affine_sum (n h : ℕ) (b : Res h) (g : Res h → ℝ) :
    (∑ y ∈ range (3^(h+1)), g ((2 : Res h)^n * y - b)) =
      ∑ v : Res h, g v := by
  let a (y : ℕ) : Res h := (2 : Res h)^n * y - b
  have hi : Set.InjOn a ↑(range (3^(h+1))) := by
    intro x hx y hy he
    change (2 : Res h)^n * x - b = (2 : Res h)^n * y - b at he
    have hcast : ((2^n * x : ℕ) : Res h) = ((2^n * y : ℕ) : Res h) := by
      push_cast
      exact sub_left_inj.mp he
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hc : Nat.Coprime (3^(h+1)) (2^n) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hall : (range (3^(h+1))).image a = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_image_of_injOn hi, card_range, card_univ, ZMod.card] <;> exact le_rfl
  rw [← hall, sum_image hi]

-- Keep scalar power rewrites away from the dependent modulus in Res h.
private theorem cancel_block (h r : ℕ) (s : ℝ) :
    (3 : ℝ)^r * s / 3^(h+1+r) = s / 3^(h+1) := by
  rw [pow_add (3 : ℝ) (h+1) r]
  field_simp <;> ring

private theorem cancel_weight (n h : ℕ) (s : ℝ) :
    (3 : ℝ)^h / 2^(n+1) * (s / 3^(h+1)) = s / (6 * 2^n) := by
  rw [pow_succ (2 : ℝ) n, pow_succ (3 : ℝ) h]
  field_simp <;> ring

theorem cylMean_affine (n h q : ℕ) (hq : h < q) (b : Res h) (g : Res h → ℝ) :
    cylMean q (fun y => g ((2 : Res h)^n * y - b)) =
      (∑ v : Res h, g v) / (3 : ℝ)^(h+1) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show h+1 ≤ q by omega)
  let f (y : ℕ) := g ((2 : Res h)^n * y - b)
  have hp (a i : ℕ) : f (a * 3^(h+1) + i) = f i := by
    unfold f
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have hs : (∑ y ∈ range (3^(h+1)), f y) = ∑ v : Res h, g v :=
    affine_sum n h b g
  have hd : (3 : ℕ)^q = 3^r * 3^(h+1) := by rw [hr, pow_add, Nat.mul_comm]
  change (∑ y ∈ range (3^q), f y) / (3 : ℝ)^q = _
  rw [hd, sum_blocks f hp, hs, Nat.cast_pow, Nat.cast_ofNat, hr]
  exact cancel_block h r _

private theorem weighted_mean (n h q : ℕ) (hq : h < q) (g : Res h → ℝ) :
    cylMean q (fun y => |(3 : ℝ)^h / 2^(n+1) *
      g ((2 : Res h)^n * y - 2*3^h)|) =
        (∑ v : Res h, |g v|) / (6 * (2 : ℝ)^n) := by
  have hc : 0 ≤ (3 : ℝ)^h / 2^(n+1) := by positivity
  have he := cylMean_affine n h q hq (2*3^h) (fun v => |g v|)
  unfold cylMean at he ⊢
  simp only [abs_mul, abs_of_nonneg hc]
  rw [← mul_sum, mul_div_assoc, he]
  exact cancel_weight n h _

theorem jointStep_mean (n q : ℕ) (hq : n < q) :
    cylMean q (fun y => |jointStep n y|) ≤ err n / (6 * (2 : ℝ)^n) := by
  let F (h y : ℕ) := (3 : ℝ)^h / 2^(n+1) *
    diff h (fun v => (freq n h v : ℝ)) ((2 : Res h)^n * y - 2*3^h)
  calc
    _ ≤ (∑ y ∈ range (3^q), ∑ h ∈ range (n+1), |F h y|) / (3 : ℝ)^q := by
      unfold cylMean
      refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
      intro y _
      exact abs_sum_le_sum_abs (fun h => F h y) _
    _ = ∑ h ∈ range (n+1), cylMean q (fun y => |F h y|) := by
      unfold cylMean
      rw [sum_comm, sum_div]
    _ = _ := by
      unfold err
      rw [sum_div]
      refine sum_congr rfl ?_
      intro h hh
      have hh' := mem_range.mp hh
      exact weighted_mean n h q (by omega) (diff h (fun v => (freq n h v : ℝ)))

theorem jointStep_decay :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, 1 ≤ n → ∀ q : ℕ, n < q →
      cylMean q (fun y => |jointStep n y|) ≤ L / (6 * (n : ℝ)^3) := by
  obtain ⟨L, hL, h⟩ := joint_of_primitive 3 (primitive_decay (3+3))
  refine ⟨L, hL, ?_⟩
  intro n hn q hq
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine (jointStep_mean n q hq).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 6 * ((n : ℝ)^3 * err n) := by ring
    _ ≤ 6 * (L * (2 : ℝ)^n) := mul_le_mul_of_nonneg_left (h n hn) (by norm_num)
    _ = _ := by ring

end CollatzDeltaOne.Positive
end
