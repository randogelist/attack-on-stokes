import CollatzFastShell.Spine.Cut

/-! BX45. Transport through doubling and disjoint union of successive shells.
The small cases use only powers of two. -/
namespace CollatzFastShell
noncomputable section
set_option autoImplicit false

private abbrev liftExponent : ℝ := 17 / 20

/-- This one rational upper bound suffices for both cumulative estimates. -/
private theorem lift_factor : (71 : ℝ) * (2 : ℝ) ^ liftExponent ≤ 128 := by
  have he : ((2 : ℝ) ^ liftExponent) ^ (20 : ℕ) = (2 : ℝ) ^ (17 : ℕ) := by
    calc
      _ = ((2 : ℝ) ^ liftExponent) ^ ((20 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (2 : ℝ) ^ (liftExponent * ((20 : ℕ) : ℝ)) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ ((17 : ℕ) : ℝ) := by
        rw [show liftExponent * ((20 : ℕ) : ℝ) = ((17 : ℕ) : ℝ) by norm_num [liftExponent]]
      _ = _ := Real.rpow_natCast _ _
  have hpos : 0 ≤ (71 : ℝ) * (2 : ℝ) ^ liftExponent :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  apply (Real.rpow_le_rpow_iff hpos (by norm_num : (0 : ℝ) ≤ 128)
    (show (0 : ℝ) < ((20 : ℕ) : ℝ) by norm_num)).mp
  rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow, he]
  norm_num

private theorem lift_scale {N M : ℕ} (h : N ≤ 2 * M) :
    71 * scale N ≤ 128 * scale M := by
  change 71 * (N : ℝ) ^ liftExponent ≤ 128 * (M : ℝ) ^ liftExponent
  have h' : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h
  have hx := Real.rpow_le_rpow (Nat.cast_nonneg N) h'
    (show 0 ≤ liftExponent by norm_num [liftExponent])
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg M)] at hx
  calc
    _ ≤ 71 * ((2 : ℝ) ^ liftExponent * (M : ℝ) ^ liftExponent) :=
      mul_le_mul_of_nonneg_left hx (by norm_num)
    _ = (71 * (2 : ℝ) ^ liftExponent) * (M : ℝ) ^ liftExponent := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right lift_factor
      (Real.rpow_nonneg (Nat.cast_nonneg M) liftExponent)

private theorem lift_small_power {N : ℕ} (hN : 2 ≤ N) (hs : N ≤ 16) :
    scale N ≤ 16 := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have he := Real.rpow_le_rpow_of_exponent_le h (show liftExponent ≤ 1 by norm_num [liftExponent])
  rw [Real.rpow_one] at he
  exact he.trans (by exact_mod_cast hs)

private theorem lift_walk_succ (n i : ℕ) :
    walk (2*n) (i+1) = walk n i := by
  rw [walk_head, even_back]

private theorem lift_rate_two : 2 ≤ rate * Real.log 2 := by
  have h23 : Real.log 2 ≤ Real.log 3 :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [rate, div_mul_eq_mul_div, le_div_iff₀ lambda_pos]
  unfold Λ
  linarith only [h23, log_two_pos]

private theorem lift_clocks {n t : ℕ} (hn : 0 < n) (h : Clocks n t) :
    Clocks (2*n) (t+1) := by
  obtain ⟨hq, ht, _, hall⟩ := h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcast : ((2*n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have hl : Real.log ((2*n : ℕ) : ℝ) = Real.log 2 + Real.log n := by
    rw [hcast, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn'.ne']
  have ho : odds (2*n) (t+1) = odds n t := by
    rw [odds, show 2*n % 2 = 0 by omega, even_back, zero_add]
  have hq' := (le_div_iff₀ lambda_pos).mp hq
  have hr := lift_rate_two
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ho, hl, le_div_iff₀ lambda_pos]
    linarith only [hq', log_two_pos]
  · rw [Nat.cast_add, Nat.cast_one, hl, mul_add]
    linarith only [ht, hr]
  · intro _
    constructor
    · rw [ho, hl, le_div_iff₀ lambda_pos]
      linarith only [hq', log_two_pos]
    · rw [Nat.cast_add, Nat.cast_one, hl, mul_add]
      linarith only [ht, hr]
  · intro b hb hmax
    have hb' : 0 < b := by linarith only [hb]
    by_cases hbn : b ≤ (n : ℝ)
    · obtain ⟨i, hi, hwalk, htime⟩ := hall b hb hbn
      refine ⟨i + 1, by omega, ?_, ?_⟩
      · rw [lift_walk_succ]
        exact hwalk
      · have hlog : Real.log (((2*n : ℕ) : ℝ) / b) =
            Real.log 2 + Real.log ((n : ℝ) / b) := by
          rw [hcast, mul_div_assoc,
            Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (div_pos hn' hb').ne']
        rw [Nat.cast_add, Nat.cast_one, hlog, mul_add]
        linarith only [htime, hr]
    · refine ⟨1, by omega, ?_, ?_⟩
      · rw [show walk (2*n) 1 = n from lift_walk_succ n 0]
        exact (lt_of_not_ge hbn).le
      · have he := Real.log_nonneg ((one_le_div₀ hb').mpr hmax)
        have hr' : 0 ≤ rate := div_nonneg (by norm_num) lambda_pos.le
        rw [Nat.cast_one]
        linarith only [mul_nonneg hr' he]

theorem lift_strict {M n : ℕ} (hn : M ≤ 2*n) (hs : Safe M n) :
    Strict (2*n) := by
  obtain ⟨hp, t, ⟨he, hfirst⟩, ht, hs⟩ := hs
  refine ⟨by omega, t + 1, ⟨?_, ?_⟩, lift_clocks hp ht, ?_⟩
  · rw [lift_walk_succ]
    exact he
  · intro i hi
    cases i with
    | zero => change 2*n ≠ 1; omega
    | succ k =>
      rw [lift_walk_succ]
      exact hfirst k (by omega)
  · intro i hpos hi
    cases i with
    | zero => omega
    | succ k =>
      rw [lift_walk_succ]
      exact lt_of_lt_of_le (hs k (by omega)) hn

theorem lift_one : Strict 1 := by
  refine ⟨by decide, 0, ⟨rfl, by intros; omega⟩, ?_, by intros; omega⟩
  refine ⟨by simp [odds], by simp, by intro h; omega, ?_⟩
  intro b hb hmax
  have he : b = 1 := le_antisymm (by simpa using hmax) hb
  subst b
  exact ⟨0, le_rfl, by norm_num [walk], by norm_num⟩

private theorem lift_safe {n N : ℕ} (h : Strict n) (hlt : n < N) : Safe N n := by
  obtain ⟨hp, t, he, ht, hs⟩ := h
  refine ⟨hp, t, he, ht, ?_⟩
  intro i hi
  by_cases hz : i = 0
  · subst i; exact hlt
  · exact lt_trans (hs i (by omega) hi) hlt

private theorem lift_mono {M N n : ℕ} (h : M ≤ N) (hs : Safe M n) : Safe N n := by
  obtain ⟨hp, t, he, ht, hs⟩ := hs
  exact ⟨hp, t, he, ht, fun i hi => lt_of_lt_of_le (hs i hi) h⟩

private theorem lift_dyadic (b : ℕ) : Strict (2^b) := by
  induction b with
  | zero => simpa only [pow_zero] using lift_one
  | succ b ih =>
    have hp : 0 < (2:ℕ)^b := by positivity
    rw [pow_succ, Nat.mul_comm]
    exact lift_strict (M := 2^b+1) (n := 2^b) (by omega) (lift_safe ih (by omega))

theorem small_shell {N : ℕ} (hN : 2 ≤ N) (hs : N ≤ 16) :
    ShellSpec N (starts N) := by
  obtain ⟨b,hb⟩ := room_exists (N := N) (x := 1) (by decide) (by omega)
  have f : 2^b < N := by simpa using hb.fits
  have g : N ≤ 2*(2^b) := by simpa using hb.full
  have le : b ≤ 8 := by
    by_contra ht
    have hh : (2:ℕ)^9 ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh
    omega
  rw [starts, if_pos hs, spare_eq hb 8, min_eq_left le]
  constructor
  · rw [Finset.card_singleton, Nat.cast_one]
    linarith only [lift_small_power hN hs]
  · intro n hn
    obtain rfl := Finset.mem_singleton.mp hn
    exact ⟨g,f,lift_safe (lift_dyadic b) f⟩

theorem strict_spec (h : ∀ N : ℕ, 2 ≤ N → ShellSpec N (starts N))
    (N : ℕ) (hN : 2 ≤ N) : StrictSpec N (strictStarts N) := by
  rw [strictStarts]
  by_cases h2 : N = 2
  · rw [if_pos h2]
    subst N
    constructor
    · rw [Finset.card_singleton, Nat.cast_one]
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 231), one_mul]
      exact lt_of_le_of_lt (lift_small_power hN (by decide)) (by norm_num)
    · intro n hn
      obtain rfl := Finset.mem_singleton.mp hn
      exact ⟨by decide, by decide, lift_one⟩
  rw [if_neg h2]
  let M := (N+1)/2
  have hm : 2 ≤ M := by dsimp [M]; omega
  have hnm : N ≤ 2*M := by dsimp [M]; omega
  obtain ⟨hcard,hS⟩ := h M hm
  constructor
  · rw [Finset.card_map]
    change scale N / 231 < ((starts M).card : ℝ)
    have hpos : 0 ≤ scale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith only [lift_scale hnm, hcard, hpos]
  · intro n hn
    change n ∈ (starts M).map twice at hn
    obtain ⟨m, hm', rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨hlo, hhi, hs⟩ := hS m hm'
    have htop : 2*M ≤ N+1 := by dsimp [M]; omega
    change N ≤ 2*(2*m) ∧ 2*m < N ∧ Strict (2*m)
    exact ⟨by omega, by omega, lift_strict hlo hs⟩

/-- Add one upper shell to a smaller initial interval. Both denominators can
already be rounded at the shell stage, as 231 * 57 < 128 * 103. -/
private theorem lift_prefix (P : ℕ → ℕ → Prop)
    (mono : ∀ {M N n : ℕ}, M ≤ N → P M n → P N n)
    (one : P 2 1) (d D : ℝ)
    (pair : (d = 128 ∧ D = 57) ∨ (d = 231 ∧ D = 103))
    (shell : ∀ N : ℕ, 2 ≤ N → ∃ S : Finset ℕ, scale N / d < (S.card : ℝ) ∧
      ∀ n ∈ S, N ≤ 2*n ∧ n < N ∧ P N n)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ S : Finset ℕ, scale N / D < (S.card : ℝ) ∧ ∀ n ∈ S, n < N ∧ P N n := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h2 : N = 2
    · subst N
      refine ⟨{1}, ?_, ?_⟩
      · rw [Finset.card_singleton, Nat.cast_one]
        have hsmall := lift_small_power hN (by decide)
        have hD : 16 < D := by
          rcases pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
        have hpos : 0 < D := lt_trans (by norm_num : (0 : ℝ) < 16) hD
        rw [div_lt_iff₀ hpos, one_mul]
        exact lt_of_le_of_lt hsmall hD
      · intro n hn
        have he := Finset.mem_singleton.mp hn
        subst n
        exact ⟨by decide, one⟩
    let M := (N+1)/2
    have hm : 2 ≤ M := by dsimp [M]; omega
    have hmN : M < N := by dsimp [M]; omega
    have hnm : N ≤ 2*M := by dsimp [M]; omega
    have htop : 2*M ≤ N+1 := by dsimp [M]; omega
    obtain ⟨A, hA, ha⟩ := shell N hN
    obtain ⟨B, hB, hb⟩ := ih M hmN hm
    have hdis : Disjoint A B := by
      refine Finset.disjoint_left.mpr ?_
      intro n hna hnb
      have h1 := (ha n hna).1
      have h2' := (hb n hnb).1
      omega
    refine ⟨A ∪ B, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, Nat.cast_add]
      have hpos : 0 ≤ scale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        linarith only [hA, hB, hpos, lift_scale hnm]
    · intro n hn
      rcases Finset.mem_union.mp hn with hna | hnb
      · exact (ha n hna).2
      · obtain ⟨hn', hp⟩ := hb n hnb
        exact ⟨lt_trans hn' hmN, mono hmN.le hp⟩

theorem bx45 (h : ∀ N : ℕ, 2 ≤ N → ShellSpec N (starts N)) (N : ℕ) (hN : 2 ≤ N) :
    StrictSpec N (strictStarts N) ∧ Cumulative N := by
  have sh : ∀ M : ℕ, 2 ≤ M → Shell M := fun M hm => ⟨starts M, h M hm⟩
  have st : ∀ M : ℕ, 2 ≤ M → StrictShell M :=
    fun M hm => ⟨strictStarts M, strict_spec h M hm⟩
  refine ⟨strict_spec h N hN, ?_, ?_⟩
  · exact lift_prefix Safe (fun {M N n} hle hs => lift_mono hle hs) (lift_safe lift_one (by decide))
      128 57 (Or.inl ⟨rfl, rfl⟩) sh N hN
  · exact lift_prefix (fun _ n => Strict n) (fun {M N n} _ hs => hs) lift_one
      231 103 (Or.inr ⟨rfl, rfl⟩) st N hN

end
end CollatzFastShell
