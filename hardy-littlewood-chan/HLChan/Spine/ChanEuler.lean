import HLChan.Spine.ChanEndpoints
import HLChan.Spine.ChanDivisors

/-!
For shifts below x, colliding primes divide a nonzero product of at most
k² differences. We pay a constant per such prime, including in the tail.
All other factors are at most one with quadratically small defect.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.AffineSingularSeriesPositivityV33
open scoped Classical Topology

namespace MasterPackage.HardyLittlewood.ChanEndpoints

private def gaps (s : Finset ℕ) : ℕ :=
  ∏ a ∈ s ×ˢ s, if a.1 < a.2 then a.2 - a.1 else 1

private theorem gaps_pos (s : Finset ℕ) : 0 < gaps s := by
  unfold gaps
  apply Finset.prod_pos
  intro a _
  split <;> omega

private theorem gaps_le {x : ℕ} (hx : 0 < x) {s : Finset ℕ}
    (hs : s ⊆ Finset.range x) : gaps s ≤ x ^ (s.card * s.card) := by
  calc
    gaps s ≤ ∏ _a ∈ s ×ˢ s, x := by
      unfold gaps
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro a ha
      have ht := Finset.mem_range.mp (hs (Finset.mem_product.mp ha).2)
      split <;> omega
    _ = _ := by rw [Finset.prod_const, Finset.card_product]

private theorem collision {s : Finset ℕ} {a b p : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (hp : p.Prime) (hab : a < b) (he : Nat.ModEq p a b) :
    p ∈ (gaps s).primeFactors := by
  refine hp.mem_primeFactors (dvd_trans ((Nat.modEq_iff_dvd' hab.le).mp he) ?_)
    (gaps_pos s).ne'
  let g (c : ℕ × ℕ) := if c.1 < c.2 then c.2 - c.1 else 1
  have hm : (a, b) ∈ s ×ˢ s := Finset.mem_product.mpr ⟨ha, hb⟩
  have hd : g (a, b) ∣ ∏ t ∈ s ×ˢ s, g t := Finset.dvd_prod_of_mem g hm
  rw [show g (a, b) = b - a by simp [g, hab]] at hd
  exact hd

private theorem distinct_roots (H : ShiftPattern) (ha : H.Admissible)
    {p : ℕ} (hp : p.Prime) (hg : p ∉ (gaps H.shifts).primeFactors) :
    H.toAffineSystem.localRootCount p = H.shifts.card := by
  refine le_antisymm ((localRootCount_le_card H.toAffineSystem ha p hp).trans_eq
    (forms_card H)) ?_
  let r (h : ℕ) := (p - h % p) % p
  have hz (h : ℕ) : (r h + h) % p = 0 := by
    dsimp [r]
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod (p - h % p) h p,
      Nat.sub_add_cancel (Nat.mod_lt h hp.pos).le, Nat.mod_self]
  unfold FiniteAffineSystem.localRootCount
  apply Finset.card_le_card_of_injOn r
  · intro h hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos),
      ⟨⟨1, h⟩, ?_, ?_⟩⟩
    · change (⟨1, h⟩ : AffineForm) ∈ H.shifts.image (fun a => (⟨1, a⟩ : AffineForm))
      exact Finset.mem_image.mpr ⟨h, hh, rfl⟩
    · simpa only [AffineForm.eval, one_mul] using hz h
  · intro a ha' b hb' he
    have hm : Nat.ModEq p (r a + a) (r a + b) := by
      change (r a + a) % p = (r a + b) % p
      rw [hz a, he, hz b]
    have hab := Nat.ModEq.add_left_cancel' (r a) hm
    rcases lt_trichotomy a b with h | h | h
    · exact (hg (collision (s := H.shifts) ha' hb' hp h hab)).elim
    · exact h
    · exact (hg (collision (s := H.shifts) hb' ha' hp h hab.symm)).elim

/-- An obstruction kills the product already among primes at most k. -/
private theorem obstruction (H : ShiftPattern) (ha : ¬ H.Admissible) :
    ∃ p ≤ H.shifts.card, H.toAffineSystem.singularFactor p = 0 := by
  unfold ShiftPattern.Admissible FiniteAffineSystem.Admissible at ha
  push Not at ha
  obtain ⟨p, hp, hall⟩ := ha
  have hfull : H.toAffineSystem.localRootCount p = p := by
    unfold FiniteAffineSystem.localRootCount
    have h : ∀ r ∈ Finset.range p, ∃ L ∈ H.toAffineSystem.forms, L.eval r % p = 0 :=
      fun r hr => hall r (Finset.mem_range.mp hr)
    rw [Finset.filter_true_of_mem h, Finset.card_range]
  have hw (r : ℕ) (hr : r < p) : ∃ h ∈ H.shifts, (r + h) % p = 0 := by
    obtain ⟨L, hL, hz⟩ := hall r hr
    change L ∈ H.shifts.image (fun a => (⟨1, a⟩ : AffineForm)) at hL
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨h, hh, by simpa [AffineForm.eval] using hz⟩
  let pick (r : ℕ) := if h : r < p then (hw r h).choose else 0
  have spec (r : ℕ) (hr : r < p) : pick r ∈ H.shifts ∧ (r + pick r) % p = 0 := by
    unfold pick
    rw [dif_pos hr]
    exact (hw r hr).choose_spec
  refine ⟨p, ?_, ?_⟩
  · rw [← Finset.card_range p]
    apply Finset.card_le_card_of_injOn pick
    · intro r hr
      exact (spec r (Finset.mem_range.mp hr)).1
    · intro a ha' b hb' he
      have h₁ : a < p := Finset.mem_range.mp ha'
      have h₂ : b < p := Finset.mem_range.mp hb'
      have hm : Nat.ModEq p (a + pick a) (b + pick a) := by
        change (a + pick a) % p = (b + pick a) % p
        rw [(spec a h₁).2, he, (spec b h₂).2]
      exact (Nat.ModEq.add_right_cancel' _ hm).eq_of_lt_of_lt h₁ h₂
  · have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [FiniteAffineSystem.singularFactor, if_pos hp, hfull, div_self hn,
      sub_self, zero_div]

private theorem bernoulli_lower (t : ℝ) (ht : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (k : ℝ) * t) * (1 - t) := by
        have h : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht)

private def eulerD (k : ℕ) : ℝ := (k : ℝ) ^ 2 * (2 : ℝ) ^ k

private theorem factor_upper (H : ShiftPattern) (ha : H.Admissible)
    {k : ℕ} (hk : 2 ≤ k) (hc : H.shifts.card = k) (p : ℕ) :
    H.toAffineSystem.singularFactor p ≤
        (if p ∈ (gaps H.shifts).primeFactors then (2 : ℝ) ^ k else 1) ∧
    H.toAffineSystem.singularFactor p - 1 ≤
        (if p ∈ (gaps H.shifts).primeFactors then eulerD k / (p : ℝ) else 0) := by
  by_cases hp : p.Prime
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have ht : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp0).2 (by linarith)
    let b := (1 - 1 / (p : ℝ)) ^ k
    have hb : 0 < b := by
      unfold b
      exact pow_pos (by linarith) _
    have hscaled : 1 ≤ (2 : ℝ)^k * b := by
      calc
        1 = (2 : ℝ)^k * (1/2 : ℝ)^k := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by linarith : 1 / 2 ≤ 1 - 1 / (p : ℝ)) k)
          (by positivity)
    have hBern : 1 - (k : ℝ) / p ≤ b := by
      simpa only [div_eq_mul_inv, one_mul, b] using
        bernoulli_lower (1 / (p : ℝ)) (by linarith) k
    rw [FiniteAffineSystem.singularFactor, if_pos hp, forms_card H, hc]
    by_cases hm : p ∈ (gaps H.shifts).primeFactors
    · simp only [if_pos hm]
      have hnum : 1 - (H.toAffineSystem.localRootCount p : ℝ) / p ≤ 1 :=
        sub_le_self _ (by positivity)
      constructor
      · exact (div_le_iff₀ hb).mpr (hnum.trans hscaled)
      · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hsq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          rw [sq]
          exact le_mul_of_one_le_right (by positivity) (by linarith only [hk'])
        have hm' : (k : ℝ) / p ≤ eulerD k / (p : ℝ) * b := by
          calc
            _ ≤ (k : ℝ) ^ 2 / p := div_le_div_of_nonneg_right hsq hp0.le
            _ ≤ ((k : ℝ) ^ 2 / p) * (2 ^ k * b) :=
              le_mul_of_one_le_right (by positivity) hscaled
            _ = _ := by unfold eulerD; ring
        apply sub_le_iff_le_add.mpr
        apply (div_le_iff₀ hb).mpr
        rw [add_mul, one_mul]
        linarith only [hnum, hm', hBern]
    · simp only [if_neg hm, distinct_roots H ha hp hm, hc]
      have hf : (1 - (k : ℝ) / p) / b ≤ 1 := (div_le_iff₀ hb).mpr (by
        rw [one_mul]; exact hBern)
      exact ⟨hf, sub_nonpos.mpr hf⟩
  · have hm : p ∉ (gaps H.shifts).primeFactors :=
      fun h => hp (Nat.prime_of_mem_primeFactors h)
    simp [FiniteAffineSystem.singularFactor, hp, hm]

private theorem prefix_bound (H : ShiftPattern) (ha : H.Admissible)
    {k : ℕ} (hk : 2 ≤ k) (hc : H.shifts.card = k) (m : ℕ) :
    |∏ p ∈ Finset.range m, H.toAffineSystem.singularFactor p| ≤
      ((2 : ℝ) ^ k) ^ (gaps H.shifts).primeFactors.card := by
  let B := (gaps H.shifts).primeFactors
  have hn (p : ℕ) (_ : p ∈ Finset.range m) :
      0 ≤ H.toAffineSystem.singularFactor p := (singularFactor_pos _ ha p).le
  rw [abs_of_nonneg (Finset.prod_nonneg hn)]
  calc
    _ ≤ ∏ p ∈ Finset.range m, if p ∈ B then (2 : ℝ) ^ k else 1 :=
      Finset.prod_le_prod hn (fun p _ => (factor_upper H ha hk hc p).1)
    _ = ((2 : ℝ) ^ k) ^ ((Finset.range m).filter (· ∈ B)).card := by
      rw [← Finset.prod_filter (p := fun p => p ∈ B) (f := fun _ => (2 : ℝ) ^ k),
        Finset.prod_const]
    _ ≤ _ := by
      have hsub : (Finset.range m).filter (· ∈ B) ⊆ B :=
        fun _ h => (Finset.mem_filter.mp h).2
      have hone : (1 : ℝ) ≤ 2 ^ k := by
        simpa only [one_pow] using
          pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) k
      exact pow_le_pow_right₀ hone (Finset.card_le_card hsub)

private theorem factor_defect (H : ShiftPattern) (ha : H.Admissible)
    {k : ℕ} (hk : 2 ≤ k) (hc : H.shifts.card = k) {N p : ℕ}
    (hN : 0 < N) (hp : N ≤ p) :
    |H.toAffineSystem.singularFactor p - 1| ≤
      (2 * eulerD k / p - 2 * eulerD k / ((p + 1 : ℕ) : ℝ)) +
        (if p ∈ (gaps H.shifts).primeFactors then eulerD k / (N : ℝ) else 0) := by
  have hd : 0 ≤ eulerD k := by unfold eulerD; positivity
  have hN' : 0 < (N : ℝ) := by positivity
  have hp' : (N : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have htel : eulerD k / (p : ℝ) ^ 2 ≤
      2 * eulerD k / p - 2 * eulerD k / ((p + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    field_simp
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hp1)]
  have hlow : 1 - H.toAffineSystem.singularFactor p ≤ eulerD k / (p : ℝ) ^ 2 := by
    have h := singularFactor_lower_defect_bound H.toAffineSystem ha p
    rw [forms_card H, hc] at h
    exact h
  have hu := (factor_upper H ha hk hc p).2
  apply abs_le.mpr
  constructor
  · have hpos : 0 ≤
        (if p ∈ (gaps H.shifts).primeFactors then eulerD k / (N : ℝ) else 0) := by
      split <;> positivity
    linarith only [hpos, hlow, htel]
  · have hpos := (show 0 ≤ eulerD k / (p : ℝ) ^ 2 by positivity).trans htel
    by_cases hm : p ∈ (gaps H.shifts).primeFactors
    · rw [if_pos hm] at hu ⊢
      linarith only [hu, hpos, div_le_div_of_nonneg_left hd hN' hp']
    · rw [if_neg hm] at hu ⊢
      linarith only [hu, hpos]

private theorem product_tail (f : ℕ → ℝ) (hf : Multipliable f)
    (B : Finset ℕ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    {N : ℕ} (hN : 0 < N)
    (hp : ∀ m : ℕ, |∏ p ∈ Finset.range m, f p| ≤ A)
    (hd : ∀ p : ℕ, N ≤ p → |f p - 1| ≤
      (2 * D / p - 2 * D / ((p + 1 : ℕ) : ℝ)) +
        (if p ∈ B then D / (N : ℝ) else 0)) :
    |(∏' p : ℕ, f p) - ∏ p ∈ Finset.range N, f p| ≤
      A * D * (2 + (B.card : ℝ)) / N := by
  let F (m : ℕ) := ∏ p ∈ Finset.range m, f p
  let R (p : ℕ) := if p ∈ B then D / (N : ℝ) else 0
  have step (m : ℕ) (hm : N ≤ m) :
      |F m - F N| ≤ A * (2 * D / N - 2 * D / m + ∑ p ∈ Finset.Ico N m, R p) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have he : F (m + 1) - F N = (F m - F N) + F m * (f m - 1) := by
        dsimp only [F]
        rw [Finset.prod_range_succ]
        ring
      rw [he, Finset.sum_Ico_succ_top hm]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h := mul_le_mul (hp m) (hd m hm) (abs_nonneg _) hA
      refine (add_le_add ih h).trans_eq ?_
      unfold R
      ring
  have hl : Tendsto (fun m => F m - F N) atTop (𝓝 ((∏' p : ℕ, f p) - F N)) :=
    hf.tendsto_prod_tprod_nat.sub tendsto_const_nhds
  have hlim : Tendsto (fun m => |F m - F N|) atTop (𝓝 |(∏' p : ℕ, f p) - F N|) := by
    simpa only [Real.norm_eq_abs] using hl.norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  have hsum : (∑ p ∈ Finset.Ico N m, R p) ≤ (B.card : ℝ) * (D / N) := by
    have hsub : (Finset.Ico N m).filter (· ∈ B) ⊆ B :=
      fun _ h => (Finset.mem_filter.mp h).2
    unfold R
    rw [← Finset.sum_filter (p := fun p => p ∈ B) (f := fun _ => D / (N : ℝ)),
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (by positivity)
  have he : A * D * (2 + (B.card : ℝ)) / N =
      A * (2 * D / N + (B.card : ℝ) * (D / N)) := by ring
  rw [he]
  exact (step m hm).trans (mul_le_mul_of_nonneg_left
    (add_le_add (sub_le_self _ (by positivity)) hsum) hA)

private theorem two_add_card (m : ℕ) : 2 + (m : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, show 0 ≤ (m : ℝ) by positivity]

private theorem charge_bound (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s : Finset ℕ, s ⊆ Finset.range x → s.card = k →
      let m := (gaps s).primeFactors.card
      ((2 : ℝ) ^ k) ^ m ≤ (x : ℝ) ^ ε ∧
        ((2 : ℝ) ^ k) ^ m * eulerD k * (2 + (m : ℝ)) ≤ (x : ℝ) ^ ε := by
  have he' : 0 < ε / 2 := half_pos he
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop he').comp tendsto_natCast_atTop_atTop
  have hd : 0 ≤ eulerD k := by unfold eulerD; positivity
  filter_upwards [omega_subpower (2 * 2 ^ k) (k * k) (ε / 2) he',
    ht.eventually (eventually_ge_atTop (1 + 2 * eulerD k)),
    eventually_gt_atTop (0 : ℕ)] with x hw hx hx0
  intro s hs hc
  let m := (gaps s).primeFactors.card
  have hg : gaps s ≤ (2 * x) ^ (k * k) := by
    have hg' := gaps_le hx0 hs
    rw [hc] at hg'
    exact hg'.trans (Nat.pow_le_pow_left (by omega) _)
  have hω : ((2 : ℝ) * 2 ^ k) ^ m ≤ (x : ℝ) ^ (ε / 2) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, m] using
      hw (gaps s) (gaps_pos s).ne' hg
  have hx' : 0 < (x : ℝ) := by positivity
  have hb : (1 + 2 * eulerD k) * ((2 : ℝ) * 2 ^ k) ^ m ≤ (x : ℝ) ^ ε := by
    refine (mul_le_mul hx hω (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hx', add_halves]
  constructor
  · have hm : ((2 : ℝ) ^ k) ^ m ≤ ((2 : ℝ) * 2 ^ k) ^ m :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num)) _
    have hone : 1 ≤ 1 + 2 * eulerD k := by linarith only [hd]
    exact hm.trans ((le_mul_of_one_le_left (by positivity) hone).trans hb)
  · refine le_trans ?_ hb
    calc
      _ ≤ ((2 : ℝ) ^ k) ^ m * eulerD k * (2 * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (two_add_card m) (by positivity)
      _ = 2 * eulerD k * ((2 : ℝ) * 2 ^ k) ^ m := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem div_cut_le (x : ℕ) :
    (x : ℝ) / ((cut x + 1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
  have hx : x ≤ (cut x + 1) ^ 2 := by
    unfold cut
    exact (show x ≤ 2 * x by omega).trans (Nat.lt_succ_sqrt' (2 * x)).le
  have hsq : Real.sqrt (x : ℝ) ≤ ((cut x + 1 : ℕ) : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by exact_mod_cast hx⟩
  rw [← Real.sqrt_eq_rpow]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (x : ℝ) = Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg x)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)

/-- The finite singular product is subpower uniformly over the entire box.
Its difference from the full Euler product costs at most x^(1/2+ε) after
multiplication by x, including for inadmissible patterns. -/
theorem euler_uniform (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ s : Finset ℕ, s ⊆ Finset.range x → s.card = k →
      |localMain s x| ≤ (x : ℝ) ^ ε ∧
      |(x : ℝ) * ((ShiftPattern.mk s).singularSeries - localMain s x)| ≤
        (x : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  filter_upwards [charge_bound k ε he, eventually_ge_atTop (k * k),
    eventually_gt_atTop (0 : ℕ)] with x hcharge hx hx0
  intro s hs hc
  let H := ShiftPattern.mk s
  by_cases ha : H.Admissible
  · obtain ⟨ha₁, ha₂⟩ := hcharge s hs hc
    have hm : Multipliable H.toAffineSystem.singularFactor := shiftSeries_converges H ha
    have ht := product_tail H.toAffineSystem.singularFactor hm (gaps s).primeFactors
      (A := ((2 : ℝ) ^ k) ^ (gaps s).primeFactors.card) (D := eulerD k)
      (by positivity) (by unfold eulerD; positivity) (Nat.succ_pos (cut x))
      (prefix_bound H ha hk hc)
      (fun p hp => factor_defect H ha hk hc (Nat.succ_pos (cut x)) hp)
    refine ⟨(prefix_bound H ha hk hc (cut x + 1)).trans ha₁, ?_⟩
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x)]
    have hb : |H.singularSeries - localMain s x| ≤
        (x : ℝ) ^ ε / ((cut x + 1 : ℕ) : ℝ) :=
      ht.trans (div_le_div_of_nonneg_right ha₂ (by positivity))
    refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans ?_
    rw [Real.rpow_add (by positivity : 0 < (x : ℝ))]
    have h := mul_le_mul_of_nonneg_right (div_cut_le x)
      (Real.rpow_nonneg (Nat.cast_nonneg x) ε)
    exact le_trans (le_of_eq (by ring)) h
  · obtain ⟨p, hp, hz⟩ := obstruction H ha
    have hp' : p ≤ k := hp.trans_eq hc
    have hz' : k ≤ cut x := by
      unfold cut
      exact Nat.le_sqrt.mpr (by omega)
    have hfin : localMain s x = 0 := by
      unfold localMain
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (show p < cut x + 1 by omega)) hz
    have hfull : (ShiftPattern.mk s).singularSeries = 0 := by
      change (∏' i : ℕ, H.toAffineSystem.singularFactor i) = 0
      exact tprod_of_exists_eq_zero ⟨p, hz⟩
    rw [hfin, hfull, sub_zero, mul_zero, abs_zero]
    constructor <;> positivity

end MasterPackage.HardyLittlewood.ChanEndpoints
