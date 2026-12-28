import CollatzNaturalClock.main

namespace CollatzNaturalClock.BX106f

open CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Fair words whose eight low ternary digits agree with −1. -/
noncomputable def richWords (K : ℕ) : Finset ℕ :=
  (fairWords 12 K).filter (fun z =>
    8 ≤ oddCount z (2*K) ∧ site z (2*K) % 6561 = 6560)

/-- Three quarters of the mass of four prescribed pairs suffices. -/
def Rich (K : ℕ) : Prop :=
  3 * 4^K ≤ 1024 * (richWords K).card

/-- The row comparison with coefficient one, at the specified anchor. -/
def AtOne (e M : ℕ) : Prop :=
  ∀ m d : ℕ, M ≤ m → Central m d →
    4^m ≤ m * 3^(m-d) * (rows e m d).card

private def lifts (n : ℕ) : Finset ℕ :=
  (Finset.range (3^n)).filter (fun v => v % 6561 = 6560)

theorem power_split {q n : ℕ} (h : q ≤ n) :
    (3 : ℕ)^q * 3^(n-q) = 3^n := by
  rw [← pow_add, Nat.add_sub_of_le h]

private theorem lifts_card {n : ℕ} (hn : 8 ≤ n) :
    (lifts n).card * 6561 ≤ 3^n := by
  have he : 6561 * (3 : ℕ)^(n-8) = 3^n := power_split hn
  have hc : (lifts n).card ≤ (Finset.range (3^(n-8))).card := by
    unfold lifts
    refine Finset.card_le_card_of_injOn (fun v => v / 6561) ?_ ?_
    · intro v hv
      have hv' := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      refine Finset.mem_range.mpr ?_
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 6561)).mpr
      rw [mul_comm, he]
      exact hv'
    · intro u hu v hv huv
      have hu' : u % 6561 = 6560 := (Finset.mem_filter.mp hu).2
      have hv' : v % 6561 = 6560 := (Finset.mem_filter.mp hv).2
      change u / 6561 = v / 6561 at huv
      have h := Nat.mod_add_div u 6561
      rw [hu', huv, ← hv', Nat.mod_add_div] at h
      exact h.symm
  rw [Finset.card_range] at hc
  rw [mul_comm, ← he]
  exact Nat.mul_le_mul_left _ hc

/-- Every admissible word of depth q ≥ 8 contributes the full mass
    3^n across the chosen lifts alone. Only the lower bound is needed. -/
private theorem fiber {s n q : ℕ} (hq : q ≤ n) (h8 : 8 ≤ q)
    (hs : s % 6561 = 6560) :
    3^n ≤ ∑ v ∈ lifts n, if s % 3^q = v % 3^q then 3^q else 0 := by
  let a := (3 : ℕ)^q
  let b := (3 : ℕ)^(n-q)
  let F := (lifts n).filter (fun v => s % a = v % a)
  have ha : 0 < a := by unfold a; positivity
  have hp : a*b = 3^n := power_split hq
  have hd : 6561 ∣ a := ⟨3^(q-8), (power_split h8).symm⟩
  have hc : (Finset.range b).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun i => s % a + a*i) ?_ ?_
    · intro i hi
      have h : i < b := Finset.mem_range.mp hi
      have he : (s % a + a*i) % a = s % a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt s ha)]
      change s % a + a*i ∈ (lifts n).filter (fun v => s % a = v % a)
      unfold lifts
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, he.symm⟩
      · rw [← hp]
        have h₁ := Nat.mul_le_mul_left a (show i + 1 ≤ b from h)
        rw [mul_add, mul_one] at h₁
        have h₂ := Nat.mod_lt s ha
        omega
      · have hh := congrArg (fun x : ℕ => x % 6561) he
        simp only [Nat.mod_mod_of_dvd (s % a + a*i) hd, Nat.mod_mod_of_dvd s hd] at hh
        exact hh.trans hs
    · intro i _ j _ he
      change s % a + a*i = s % a + a*j at he
      exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel he)
  rw [Finset.card_range] at hc
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  change 3^n ≤ F.card * a
  calc
    _ = b*a := by rw [mul_comm b a, hp]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private theorem total_mass (K : ℕ) :
    (richWords K).card * 3^(2*K) ≤ ∑ v ∈ lifts (2*K), fairMass 12 K v := by
  unfold fairMass
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ fairWords 12 K,
          if 8 ≤ oddCount z (2*K) ∧ site z (2*K) % 6561 = 6560 then 3^(2*K) else 0 := by
      unfold richWords
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      by_cases h : 8 ≤ oddCount z (2*K) ∧ site z (2*K) % 6561 = 6560
      · rw [if_pos h]
        have hq : oddCount z (2*K) ≤ 2*K := by
          simpa only [show oddCount z 0 = 0 by rfl, zero_add, Nat.sub_zero] using
            odd_lip z (show 0 ≤ 2*K by omega)
        exact fiber hq h.1 h.2
      · rw [if_neg h]
        exact Nat.zero_le _

/-- (NC20) for s = 4, with the exact coefficient 19683 / 1024. -/
theorem amplify_exact {K : ℕ} (hK : 4 ≤ K) (hr : Rich K) :
    ∃ v : ℕ, v < 3^(2*K) ∧ v % 6561 = 6560 ∧
      19683 * 4^K ≤ 1024 * fairMass 12 K v := by
  let S := lifts (2*K)
  have h8 : 8 ≤ 2*K := by omega
  have hc : S.card * 6561 ≤ 3^(2*K) := lifts_card h8
  have hmem : 6560 ∈ S := by
    unfold S lifts
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by decide⟩
    exact lt_of_lt_of_le (by decide : 6560 < (3 : ℕ)^8)
      (Nat.pow_le_pow_right (by decide) h8)
  by_contra hn
  have hu (v : ℕ) (hv : v ∈ S) :
      1024 * fairMass 12 K v < 19683 * 4^K := by
    unfold S lifts at hv
    obtain ⟨hv₁,hv₂⟩ := Finset.mem_filter.mp hv
    exact lt_of_not_ge (fun h => hn ⟨v, Finset.mem_range.mp hv₁, hv₂, h⟩)
  have hlt : (∑ v ∈ S, 1024 * fairMass 12 K v) <
      ∑ _v ∈ S, 19683 * 4^K :=
    Finset.sum_lt_sum (fun v hv => (hu v hv).le) ⟨6560, hmem, hu 6560 hmem⟩
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
  refine (not_lt_of_ge ?_) hlt
  calc
    _ = 3 * 4^K * (S.card * 6561) := by ring
    _ ≤ 1024 * (richWords K).card * 3^(2*K) := Nat.mul_le_mul hr hc
    _ = 1024 * ((richWords K).card * 3^(2*K)) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (total_mass K)

theorem amplify {K : ℕ} (hK : 4 ≤ K) (hr : Rich K) :
    ∃ v : ℕ, v % 3 ≠ 0 ∧ 16 * 4^K ≤ fairMass 12 K v := by
  obtain ⟨v, _, hres, hmass⟩ := amplify_exact hK hr
  have hunit := congrArg (fun x : ℕ => x % 3) hres
  change v % 6561 % 3 = 6560 % 3 at hunit
  rw [Nat.mod_mod_of_dvd v (by decide : 3 ∣ 6561)] at hunit
  refine ⟨v, by omega, ?_⟩
  have hp : 0 < (4 : ℕ)^K := by positivity
  omega

/-- The factor 16 leaves enough slack after the prefix factor 13. -/
private theorem seed_one {K W V f u : ℕ} (hK : 4 ≤ K) (hW : 0 < W)
    (hf : 16 * W ≤ f) (hu : V * f ≤ 13 * W * u) :
    (K+1+1) * V ≤ (K+1) * u := by
  have h : 16 * V ≤ 13 * u := by
    refine Nat.le_of_mul_le_mul_left ?_ hW
    calc
      _ = V * (16 * W) := by ring
      _ ≤ V * f := Nat.mul_le_mul_left _ hf
      _ ≤ 13 * W * u := hu
      _ = _ := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 13 by decide)
  calc
    _ = 13*(K+1+1) * V := by ring
    _ ≤ 16*(K+1) * V := Nat.mul_le_mul_right _ (by omega)
    _ = (K+1) * (16 * V) := by ring
    _ ≤ (K+1) * (13 * u) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem drop_one {k V u w : ℕ}
    (h : (k+1)*((k+1)*(k+2))*u ≤ (k+1)*((k+1)*(k+2))*w + 1*V) :
    (k+1)*(k+2)*u ≤ (k+1)*(k+2)*w + V := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k+1 by omega)
  calc
    _ = (k+1)*((k+1)*(k+2))*u := by ring
    _ ≤ (k+1)*((k+1)*(k+2))*w + 1*V := h
    _ ≤ (k+1)*((k+1)*(k+2))*w + (k+1)*V :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

/-- Only residue digits through 2K are needed at the fixed cut.
    In particular the prefix threshold can be shared by all lifts. -/
theorem mass_at_cut {e e₀ K : ℕ} (m d : ℕ)
    (he : 2^e % 3^(2*K) = 2^e₀ % 3^(2*K)) :
    mass e 12 m d K = mass e₀ 12 m d K := by
  classical
  have hr (z : ℕ) : 2^e % 3^(tailOnes m K z) = 2^e₀ % 3^(tailOnes m K z) := by
    have hu : tailOnes m K z ≤ 2*K := by
      have hl := odd_lip z (show 2*(m-K) ≤ 2*m by omega)
      unfold tailOnes
      omega
    have hd : 3^(tailOnes m K z) ∣ 3^(2*K) :=
      ⟨3^(2*K-tailOnes m K z), (power_split hu).symm⟩
    have h := congrArg (fun x : ℕ => x % 3^(tailOnes m K z)) he
    simpa only [Nat.mod_mod_of_dvd (2^e) hd, Nat.mod_mod_of_dvd (2^e₀) hd] using h
  have hs : words e 12 m d K = words e₀ 12 m d K := by
    apply Finset.ext
    intro z
    simp only [words, Finset.mem_filter, test, hr z]
  unfold mass
  rw [hs]

/-- At every large enough lift of the same unit, the common threshold
    is inherited from one application of the prefix comparison. -/
theorem at_one_class {J K : ℕ} (hK : 4 ≤ K) (hJ : J ≤ K)
    (hr : Rich K) (hp : Prefix 12 13 J) (hv : Variation 12 1 J) :
    ∃ v M : ℕ, v % 3 ≠ 0 ∧ ∀ e : ℕ, 32 * cap 12 ≤ 2^e →
      2^e % 3^(2*K) = v % 3^(2*K) → AtOne e M := by
  obtain ⟨v,hu,hf⟩ := amplify hK hr
  obtain ⟨e₀,_,h₀⟩ := anchor_power v (2*K) 0 hu
  obtain ⟨M,hm⟩ := hp K hJ v e₀ hu h₀
  refine ⟨v,M+K+5,hu,?_⟩
  intro e he heq m d hM hc
  have hd : d < m := by
    by_contra! hdm
    have h₁ := Nat.pow_le_pow_left hdm 2
    have h₂ := hc.2.1
    have h₃ := Nat.mul_lt_mul_of_pos_right (show 4 < m by omega)
      (show 0 < m by omega)
    rw [pow_two m] at h₁
    exact (not_lt_of_ge (h₁.trans h₂)) h₃
  have hu₀ := hm m d (by omega) hc
  rw [← mass_at_cut m d (heq.trans h₀.symm)] at hu₀
  have hs := seed_one (K := K) (W := 4^K) hK (by positivity) hf hu₀
  have htel : 4^m ≤ m * mass e 12 m d m := by
    refine telescope (K := K) (m := m) (A := 1) (V := 4^m)
      (fun k => m * mass e 12 m d k) (by omega) hs ?_
    intro k hk hkm
    rw [one_mul (4^m)]
    exact drop_one (V := 4^m) (hv e m d k (by omega) hc (hJ.trans hk) hkm)
  calc
    _ ≤ m * mass e 12 m d m := htel
    _ ≤ m * (3^(m-d) * (rows e m d).card) :=
      Nat.mul_le_mul_left _ (terminal_mass hd he)
    _ = _ := (mul_assoc _ _ _).symm

/-- A ternary period of powers of two, by cubing at the next digit. -/
private theorem period_block (j : ℕ) :
    ∃ t : ℕ, (2 : ℕ)^(2*3^j) = 1 + 3^(j+1)*t := by
  induction j with
  | zero => exact ⟨1, by decide⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 3*3^j*t^2 + 3*(3^j)^2*t^3, ?_⟩
    rw [pow_succ (3 : ℕ) j, ← mul_assoc (2 : ℕ) (3^j) 3,
      pow_mul (2 : ℕ) (2 * 3^j) 3, ht, pow_succ (3 : ℕ) (j+1), pow_succ (3 : ℕ) j]
    ring

theorem period_shift {n : ℕ} (hn : 0 < n) (e t : ℕ) :
    2^(e + t * (2*3^(n-1))) % 3^n = 2^e % 3^n := by
  obtain ⟨a, ha⟩ := period_block (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n from hn)] at ha
  induction t with
  | zero => rw [zero_mul, add_zero]
  | succ t ih =>
    let p := 2*3^(n-1)
    have he : (2 : ℕ)^(e + (t+1)*p) =
        2^(e+t*p) + 3^n * (2^(e+t*p) * a) := by
      rw [add_mul t 1 p, one_mul, ← add_assoc, pow_add (2 : ℕ) (e+t*p) p]
      change 2^(e+t*p) * 2^(2*3^(n-1)) = _
      rw [ha]
      ring
    change 2^(e + (t+1)*p) % 3^n = 2^e % 3^n
    rw [he, Nat.add_mul_mod_self_left]
    exact ih

/-- The same row lower bound with coefficient one holds throughout
    an arithmetic progression, beginning beyond any requested exponent. -/
theorem at_one_progression {J K : ℕ} (hK : 4 ≤ K) (hJ : J ≤ K)
    (hr : Rich K) (hp : Prefix 12 13 J) (hv : Variation 12 1 J) :
    ∃ M : ℕ, ∀ b : ℕ, ∃ e : ℕ, b ≤ e ∧
      ∀ t : ℕ, AtOne (e + t * (2 * 3^(2*K-1))) M := by
  obtain ⟨v,M,hu,h⟩ := at_one_class hK hJ hr hp hv
  refine ⟨M, ?_⟩
  intro b
  obtain ⟨e,he,hmod⟩ := anchor_power v (2*K) (32*cap 12 + 2^b) hu
  have hb : b ≤ e := by
    by_contra! he'
    have hle : (2 : ℕ)^e ≤ 2^b := Nat.pow_le_pow_right (by decide) he'.le
    have hc : 0 < 32 * cap 12 := by unfold cap; positivity
    omega
  refine ⟨e,hb,?_⟩
  intro t
  apply h
  · have h₀ := (Nat.le_add_right (32*cap 12) (2^b)).trans he
    exact h₀.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right e _))
  · exact (period_shift (n := 2*K) (by omega) e t).trans hmod

theorem local_mass_one {J K : ℕ} (hK : 4 ≤ K) (hJ : J ≤ K)
    (hr : Rich K) (hp : Prefix 12 13 J) (hv : Variation 12 1 J) : LocalMass := by
  obtain ⟨v,M,hu,h⟩ := at_one_class hK hJ hr hp hv
  obtain ⟨e,he,hmod⟩ := anchor_power v (2*K) (32*cap 12) hu
  refine ⟨e,1,M,le_rfl,?_⟩
  intro m d hM hd
  rw [one_mul]
  exact h e he hmod m d hM hd

end CollatzNaturalClock.BX106f
