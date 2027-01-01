import CollatzDeltaOne.AveragedPrefixes.Spine.Amplification

/-! A parity split valid both at infinite time and with finite deadlines. -/
namespace CollatzDeltaOne.AveragedPrefixes
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

def through (P : ℕ → Prop) (n : ℕ) : ℕ := ((Icc 1 n).filter P).card
def initial (P : ℕ → Prop) (n : ℕ) : ℕ := ((range n).filter P).card

private theorem through_succ (P : ℕ → Prop) (n : ℕ) :
    through P (n+1) = through P n + (if P (n+1) then 1 else 0) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hn : n+1 ∉ (Icc 1 n).filter P := by simp
  unfold through
  rw [he, filter_insert]
  by_cases h : P (n+1) <;> simp [h, hn]

private theorem initial_succ (P : ℕ → Prop) (n : ℕ) :
    initial P (n+1) = initial P n + (if P n then 1 else 0) := by
  have hn : n ∉ (range n).filter P := by simp
  unfold initial
  rw [range_add_one, filter_insert]
  by_cases h : P n <;> simp [h, hn]

theorem parity_split (P E O : ℕ → Prop)
    (he : ∀ i, P (2*(i+1)) ↔ E (i+1))
    (ho : ∀ i, P (2*i+1) ↔ O i) (n : ℕ) :
    through P (2*n) = through E n + initial O n := by
  induction n with
  | zero => simp [through, initial]
  | succ n ih =>
    have h2 : P (2*n+1+1) ↔ E (n+1) := by
      rw [show 2*n+1+1 = 2*(n+1) by omega]
      exact he n
    rw [show 2*(n+1) = 2*n+1+1 by omega, through_succ P, through_succ P,
        through_succ E, initial_succ, ih]
    simp only [h2, ho n]
    omega

theorem step_even (i : ℕ) : step (2*i) = i := by
  unfold step
  split <;> omega

theorem step_odd_pair (i : ℕ) : step (step (2*i+1)) = 3*i+2 := by
  have he : step (2*i+1) = 2*(3*i+2) := by
    unfold step
    split <;> omega
  rw [he, step_even]

theorem settled_next (x : ℕ) : reachesOne x ↔ reachesOne (step x) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change x = 1 at hk
      subst x
      exact ⟨2, rfl⟩
    | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by rw [Function.iterate_succ_apply, hk]⟩

theorem odd_iff (i : ℕ) : reachesOne (2*i+1) ↔ reachesOne (3*i+2) := by
  rw [settled_next (2*i+1), settled_next (step (2*i+1)), step_odd_pair]

theorem count_split (n : ℕ) : count (2*n) = count n + apCount 3 2 n := by
  exact parity_split reachesOne reachesOne (fun i => reachesOne (3*i+2))
    (fun i => by rw [settled_next (2*(i+1)), step_even]) odd_iff n

theorem odds_eq_ap (n : ℕ) : (odds (2*n)).card = apCount 3 2 n := by
  have he : ∀ i : ℕ, (Odd (2*(i+1)) ∧ reachesOne (2*(i+1))) ↔ False := by
    intro i
    constructor
    · rintro ⟨⟨j,hj⟩,_⟩
      omega
    · exact False.elim
  have ho : ∀ i : ℕ, (Odd (2*i+1) ∧ reachesOne (2*i+1)) ↔ reachesOne (3*i+2) :=
    fun i => (and_iff_right (show Odd (2*i+1) from ⟨i,rfl⟩)).trans (odd_iff i)
  have hz : through (fun _ => False) n = 0 := by simp [through]
  have h := parity_split (fun x => Odd x ∧ reachesOne x) (fun _ => False)
    (fun i => reachesOne (3*i+2)) he ho n
  rw [hz, zero_add] at h
  have eq : (odds (2*n)).card = through (fun x => Odd x ∧ reachesOne x) (2*n) := by
    unfold odds through
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter]
  exact eq.trans h

theorem progression_cutoff {K : ℕ} (hk : 9 ≤ K) (h : IntervalBound K)
    (n : ℕ) (hn : 1 ≤ n) : 3*n+2 ≤ K * apCount 3 2 n := by
  have ho := finite_odds hk h (2*n) (by omega)
  rw [odds_eq_ap] at ho
  omega

/-- The factor 2 accounts for the cutoff of the left count. -/
theorem difference_limit {A B R : ℕ → ℕ} {p : ℝ}
    (ha : Tendsto (fun n => (A n : ℝ) / ((2*n : ℕ) : ℝ)) atTop (𝓝 p))
    (hb : Tendsto (fun n => (B n : ℝ) / n) atTop (𝓝 p))
    (e : ∀ᶠ n in atTop, A n = B n + R n) :
    Tendsto (fun n => (R n : ℝ) / n) atTop (𝓝 p) := by
  have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have ht := (hc.mul ha).sub hb
  rw [show (2 : ℝ)*p-p = p by ring] at ht
  refine ht.congr' ?_
  filter_upwards [e, eventually_gt_atTop (0 : ℕ)] with n he hn
  change 2 * ((A n : ℝ) / ((2*n : ℕ) : ℝ)) - (B n : ℝ) / n = (R n : ℝ) / n
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hp.ne'] <;> ring

theorem two_mul_top : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  omega

theorem ap32_limit {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) := by
  unfold HasDensity at hd
  exact difference_limit (A := fun n => count (2*n)) (B := count) (R := apCount 3 2)
    (hd.comp two_mul_top) hd (Eventually.of_forall count_split)

theorem density_le_one {δ : ℝ} (hd : HasDensity δ) : δ ≤ 1 := by
  unfold HasDensity at hd
  refine le_of_tendsto hd ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hc : count n ≤ n := by
    unfold count
    exact (card_filter_le _ _).trans (by rw [Nat.card_Icc] <;> omega)
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
  rw [one_mul]
  exact_mod_cast hc

private theorem zero_misses : ¬ reachesOne 0 := by
  have hz : ∀ t : ℕ, step^[t] 0 = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply, show step 0 = 0 by rfl, ih]
  rintro ⟨t, h⟩
  exact Nat.zero_ne_one ((hz t).symm.trans h)

theorem ap_count_shift (n : ℕ) : apCount 1 0 (n+1) = count n := by
  have hh : (range (n+1)).filter (fun i => reachesOne (1*i+0)) =
      (Icc 1 n).filter reachesOne := by
    ext x
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, mem_Icc, one_mul, add_zero]
    constructor
    · rintro ⟨hu, hr⟩
      have ne : x ≠ 0 := by rintro rfl; exact zero_misses hr
      exact ⟨⟨Nat.pos_of_ne_zero ne, hu⟩, hr⟩
    · exact fun ⟨⟨_, hu⟩, hr⟩ => ⟨hu, hr⟩
  exact congrArg Finset.card hh

theorem inclusive {δ : ℝ} (h : AllProgressions δ) : HasDensity δ := by
  have hs : Tendsto (fun n : ℕ => (count n : ℝ) / ((n : ℝ)+1)) atTop (𝓝 δ) := by
    simpa only [Function.comp_def, ap_count_shift, Nat.cast_add, Nat.cast_one] using
      (h 1 0 (by decide)).comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / n) atTop (𝓝 1) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add he)
  have hp := hs.mul ht
  rw [mul_one] at hp
  unfold HasDensity
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp' : 0 < (n : ℝ) + 1 := by positivity
  change (count n : ℝ) / ((n : ℝ)+1) * (1 + (1 : ℝ) / n) = (count n : ℝ) / n
  field_simp [hn'.ne', hp'.ne'] <;> ring

end
end CollatzDeltaOne.AveragedPrefixes
