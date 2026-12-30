import CollatzDeltaOne.PrimeTransfer.Component.FreeNode
import CollatzDeltaOne.Positive.TowardOne.Median

/-! A bound for the reciprocal sum of the predecessors of a general node.
The private realization and telescoping lemmas here are adapted from
Positive/Spine/Orbit.lean and Close.lean at 2c3f98d389c2. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Component
open Finset CollatzAP CollatzUniformPrefixBound Positive
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem odds_first (t n : ℕ) :
    Inverse.odds (t+1) n = Inverse.odds t (H n) + n % 2 := by
  have h : Inverse.odds 1 n = n % 2 := by simp [Inverse.odds]
  rw [Inverse.odds_cut t 1, h] <;> rfl

private theorem predecessor (n : ℕ) (b : Bool)
    (h : 2*n ≡ b.toNat [MOD 3^b.toNat]) :
    ∃ m : ℕ, H m = n ∧ m % 2 = b.toNat ∧ 2*n = 3^b.toNat*m + b.toNat := by
  cases b with
  | false =>
    have hf : 2*n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right 2 n)
    refine ⟨2*n, ?_, hf, ?_⟩
    · rw [H, if_pos hf, Nat.mul_comm 2 n, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    · simp [Bool.toNat_false]
  | true =>
    change (2*n) % 3 = 1 at h
    refine ⟨(2*n-1)/3, ?_⟩
    simp only [H, Bool.toNat_true, pow_one]
    split <;> omega

private theorem realize {t : ℕ} (y : ℕ) (w : Word t) (h : Legal y w) :
    ∃ n : ℕ, orbit t n = y ∧ Inverse.odds t n = wt w ∧
      2^t*y = 3^wt w*n + offset w := by
  induction t with
  | zero => exact ⟨y, by simp [Inverse.odds, wt, offset]⟩
  | succ t ih =>
    obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit t).surjective w
    rw [Legal, wt_head, offset_head, pow_add (3:ℕ) (wt v) b.toNat, pow_succ (2:ℕ) t,
      show 2^t * 2 * y = 2 * (2^t * y) by ring] at h
    have hv : Legal y v := by
      have hh := (h.of_dvd (dvd_mul_right (3^wt v) (3^b.toNat))).symm
      rw [Nat.add_modulus_mul_modEq_iff] at hh
      have hc : Nat.Coprime (3^wt v) 2 :=
        (show Nat.Coprime 3 2 by decide).pow_left _
      exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hh.symm
    obtain ⟨n,ho,hw,ha⟩ := ih v hv
    have hb : 2*n ≡ b.toNat [MOD 3^b.toNat] := by
      have hh : 3^wt v*(2*n) + 2*offset v ≡ 3^wt v*b.toNat + 2*offset v
          [MOD 3^wt v * 3^b.toNat] := by
        rw [ha, show 2 * (3^wt v * n + offset v) =
          3^wt v * (2*n) + 2*offset v by ring, Nat.add_comm (2*offset v)] at h
        exact h
      exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^wt v ≠ 0)
        (Nat.ModEq.add_right_cancel' _ hh)
    obtain ⟨m,hm,hp,he⟩ := predecessor n b hb
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [orbit_succ_first, hm, ho]
    · rw [odds_first, hm, hw, hp, wt_head]
    · rw [wt_head, offset_head, pow_add (3:ℕ) (wt v) b.toNat, pow_succ (2:ℕ) t,
        show 2^t * 2 * y = 2 * (2^t * y) by ring, ha]
      calc
        _ = 3^wt v * (2*n) + 2*offset v := by ring
        _ = _ := by rw [he]; ring


def bank (t y : ℕ) := (Icc 1 (2^t*y)).filter fun n => orbit t n = y

lemma zero_orbit (k : ℕ) : orbit k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit_succ, ih]; rfl

theorem bank_bound {t y : ℕ} (hy : 0 < y) (S : Finset (Word t)) :
    mass S y ≤ ∑ n ∈ bank t y, (y:ℝ) / n := by
  let T := S.filter (Legal y)
  have ex (w : Word t) : ∃ n : ℕ, Legal y w →
      orbit t n = y ∧ Inverse.odds t n = wt w ∧ 2^t*y = 3^wt w*n + offset w := by
    by_cases h : Legal y w
    · obtain ⟨n,hn⟩ := realize y w h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using ex
  have hs (w : Word t) (hw : w ∈ T) := hf w (mem_filter.mp hw).2
  have hi : Set.InjOn f (↑T : Set (Word t)) := by
    intro w hw v hv he
    obtain ⟨_,ho,ha⟩ := hs w hw
    obtain ⟨_,hp,hb⟩ := hs v hv
    have heq : wt w = wt v := by rw [← ho, ← hp, he]
    rw [heq, he] at ha
    exact offset_injective w v heq (Nat.add_left_cancel (ha.symm.trans hb))

  have sub : T.image f ⊆ bank t y := by
    intro n hn
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
    obtain ⟨he,_,ha⟩ := hs w hw
    have hp : 0 < f w := by
      by_contra! h
      rw [show f w = 0 by omega, zero_orbit] at he
      omega
    have hl := Nat.mul_le_mul_right (f w) (show 1 ≤ 3^wt w by exact Nat.pow_pos (by decide))
    rw [one_mul] at hl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,by omega⟩,he⟩
  have cmp (w : Word t) (h : w ∈ T) :
      (3:ℝ)^wt w / 2^t ≤ y / (f w : ℝ) := by
    have hp := (mem_Icc.mp (mem_filter.mp (sub (mem_image_of_mem f h))).1).1
    have ha := (hs w h).2.2
    have hu : 3^wt w*f w ≤ y*2^t := by rw [mul_comm y]; omega
    have hpos : (0:ℝ) < f w := by exact_mod_cast (show 0 < f w from hp)
    rw [div_le_div_iff₀ (by positivity) hpos]
    exact_mod_cast hu
  calc
    mass S y = ∑ w ∈ T, (3:ℝ)^wt w / 2^t := by unfold mass; rw [← sum_filter]
    _ ≤ ∑ w ∈ T, (y:ℝ) / f w := sum_le_sum cmp
    _ = ∑ n ∈ T.image f, (y:ℝ) / n := by rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

private theorem payment {K : ℝ} (hK : 0 ≤ K) {t : ℕ} (ht : 0 < t) :
    K / ((t:ℝ)+1)^2 ≤ K / (t:ℝ) - K / ((t+1:ℕ):ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_succ]
  calc
    _ ≤ K / ((t:ℝ) * (t+1)) := by
      apply div_le_div_of_nonneg_left hK (by positivity)
      nlinarith
    _ = _ := by field_simp <;> ring

private theorem persist {K : ℝ} (hK : 0 ≤ K) {T y : ℕ}
    (hp : 0 < T) (hk : K / (T:ℝ) ≤ 1/4) (hi : 3/8 ≤ value T y)
    (hs : ∀ t ≥ T, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∀ t ≥ T, 1/8 ≤ value t y := by
  have ht : ∀ t ≥ T, value T y - K / (T:ℝ) ≤ value t y - K / (t:ℝ) := by
    intro t h
    induction t, h using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih =>
      linarith only [ih, hs t h, payment hK (hp.trans_le h)]
  intro t h
  have hn : 0 ≤ K / (t:ℝ) := div_nonneg hK (Nat.cast_nonneg _)
  linarith only [ht t h, hi, hk, hn]


/-- Keeping only the lighter half lets the pivot search use half the depth. -/
def Reserve (T : ℕ) : Prop :=
  ∃ a : ℕ, ∀ y : ℕ, 0 < y → y ≡ a [MOD 3^(TowardOne.Median.rank T)] →
    ∀ t ≥ T, (1:ℝ)/8 ≤ ∑ n ∈ bank t y, (y:ℝ)/n

theorem reserve_of_rate {K : ℝ} {T : ℕ} (hT : 2 ≤ T) (hK : 0 ≤ K)
    (hk : K / (T:ℝ) ≤ 1/4)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    Reserve T := by
  have hp : 0 < T := by omega
  obtain ⟨a,_,ha⟩ := TowardOne.Median.kept_high T hT
  refine ⟨a,?_⟩
  intro y hy he t ht
  have hstart : 3/8 ≤ value T y := by
    apply le_trans _ (TowardOne.Median.kept_lower T y)
    rw [TowardOne.Median.kept_congr (t := T) he]
    exact ha
  have hkeep := persist hK hp hk hstart (fun u hu => hs u hu y) t ht
  exact hkeep.trans ((value_upper t y).trans (bank_bound hy univ))

theorem reserve_exists : ∃ T : ℕ, Reserve T := by
  obtain ⟨K,hK,N,hs⟩ := Positive.rate
  obtain ⟨B,hB⟩ := exists_nat_gt (4*K)
  let T := N+B+2
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hN : N ≤ T := by dsimp [T]; omega
  have hp : 0 < T := by omega
  have hk : K / (T:ℝ) ≤ 1/4 := by
    have hu : (B:ℝ) ≤ T := by exact_mod_cast (show B ≤ T by dsimp [T]; omega)
    rw [div_le_iff₀ (show (0:ℝ) < T by exact_mod_cast hp)]
    linarith only [hu,hB]

  exact ⟨T, reserve_of_rate hT hK hk (fun u hu => hs u (hN.trans hu))⟩

#print axioms bank_bound
#print axioms reserve_exists
end CollatzDeltaOne.PrimeTransfer.Component
end
