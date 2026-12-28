import CollatzNaturalClock.NaturalClosure.Spine.Rich
import CollatzNaturalClock.NaturalClosure.Spine.Completion

namespace CollatzNaturalClock.BX106f.LongRun

open CollatzNaturalClock.BX106 CollatzNaturalClock.BX106a
open CollatzNaturalClock.BX106e CollatzNaturalClock.BX106f

set_option autoImplicit false
set_option maxHeartbeats 1500000

/- A run of s forced pairs occupies a fraction 4^(-s) of the words
   and fixes 2s ternary digits.  The barrier costs at most s+8. -/

noncomputable def runWords (s K : ℕ) : Finset ℕ :=
  (fairWords (s+8) K).filter (fun z =>
    2*s ≤ oddCount z (2*K) ∧ site z (2*K) % 3^(2*s) = 3^(2*s)-1)

private def forcePairs : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, u => u
  | s+1, u => pair11 (forcePairs s u)

private theorem pairs_add (s : ℕ) (u : ℕ → ℕ) (i : ℕ) :
    forcePairs s u (2*(i+s)) = 2*s + u (2*i) := by
  induction s with
  | zero => simp [forcePairs]
  | succ s ih =>
    change pair11 (forcePairs s u) (2*((i+s)+1)) = _
    rw [pair11_add, ih]
    omega

private theorem run_branch (s k : ℕ) (F : (ℕ → ℕ) → ℕ) :
    walk k (fun u => F (forcePairs s u)) ≤ walk (k+s) F := by
  induction s generalizing F with
  | zero => exact le_rfl
  | succ s ih =>
    exact (ih (with11 F)).trans (branch_le (k+s) F)

private def marked (s k : ℕ) (u : ℕ → ℕ) : Prop :=
  u (2*s) = 2*s ∧ ∀ i : ℕ, i ≤ k → 20 * u (2*(i+s)) ≤ 21*i + 40*s + 160

private noncomputable def testMark (s k : ℕ) (u : ℕ → ℕ) : ℕ := by
  classical
  exact if marked s k u then 1 else 0

private theorem marked_lower (s k : ℕ) :
    live 160 k ≤ walk (k+s) (testMark s k) := by
  classical
  refine le_trans ?_ (run_branch s k (testMark s k))
  unfold live walk
  apply Finset.sum_le_sum
  intro z _
  let u := suffix (2*k) z
  have hu : u 0 = 0 := by simp [u, suffix]
  change testBelow 160 k u ≤ testMark s k (forcePairs s u)
  unfold testBelow testMark
  by_cases h : below 160 k u
  · have hmarked : marked s k (forcePairs s u) := by
      constructor
      · simpa only [zero_add, mul_zero, hu, add_zero] using pairs_add s u 0
      · intro i hi
        rw [pairs_add]
        have := h i hi
        omega
    rw [if_pos h, if_pos hmarked]
  · rw [if_neg h]
    exact Nat.zero_le _

theorem minus_one {x P : ℕ} (hp : 0 < P) (hd : P ∣ x+1) :
    x % P = P-1 := by
  obtain ⟨t, ht⟩ := hd
  cases t with
  | zero => rw [mul_zero] at ht; omega
  | succ t =>
    rw [Nat.mul_succ] at ht
    have he : x = (P-1) + P*t := by omega
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : P-1 < P)]

private theorem marked_rich {s k z : ℕ} (hs : 1 ≤ s) (hz : z < 4^(k+s))
    (hm : marked s k (suffix (2*(k+s)) z)) :
    z ∈ runWords s (k+s) := by
  classical
  have ht := hm.1
  have hq : 2*s ≤ oddCount z (2*(k+s)) := by
    unfold suffix at ht
    omega
  have hu := unit_of_positive z (2*(k+s)) (by omega)
  have hd := odd_run (by omega : 2*s ≤ 2*(k+s)) ht
  have hv := minus_one (by positivity : 0 < (3:ℕ)^(2*s)) hd
  rw [runWords, Finset.mem_filter, fairWords, Finset.mem_filter, Finset.mem_range]
  refine ⟨⟨hz, ?_⟩, hq, hv⟩
  refine ⟨by omega,hu,?_⟩
  intro i hi
  rw [← suffix_pair]
  by_cases h : s ≤ i
  · have hh := hm.2 (i-s) (by omega)
    rw [Nat.sub_add_cancel h] at hh
    omega
  · have hl := odd_lip z (Nat.sub_le (2*(k+s)) (2*i))
    unfold suffix
    omega

private theorem marked_upper {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    walk (k+s) (testMark s k) ≤ (runWords s (k+s)).card := by
  classical
  let P := fun z => marked s k (suffix (2*(k+s)) z)
  have he : walk (k+s) (testMark s k) = ((Finset.range (4^(k+s))).filter P).card := by
    unfold walk testMark P
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [he]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hz
  exact marked_rich hs (Finset.mem_range.mp hr) hm

theorem run_count {s K : ℕ} (hs : 1 ≤ s) (hK : s ≤ K) :
    3*4^K ≤ (4*4^s)*(runWords s K).card := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hK
  rw [hk, Nat.add_comm s k]
  have hh := (marked_lower s k).trans (marked_upper hs k)
  calc
    _ = 4^s * (3 * 4^k) := by rw [pow_add]; ring
    _ ≤ 4^s * (4 * live 160 k) := Nat.mul_le_mul_left _ (live_three_quarters k)
    _ = (4*4^s) * live 160 k := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

private def lifts (r n : ℕ) : Finset ℕ :=
  (Finset.range (3^n)).filter (fun v => v % 3^r = 3^r-1)

private theorem lifts_card {r n : ℕ} (hn : r ≤ n) :
    (lifts r n).card * (3^r) ≤ 3^n := by
  have he : (3^r) * (3 : ℕ)^(n-r) = 3^n := power_split hn
  have hc : (lifts r n).card ≤ (Finset.range (3^(n-r))).card := by
    unfold lifts
    refine Finset.card_le_card_of_injOn (fun v => v / (3^r)) ?_ ?_
    · intro v hv
      have hv' := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      refine Finset.mem_range.mpr ?_
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (3:ℕ)^r)).mpr
      rw [mul_comm, he]
      exact hv'
    · intro u hu v hv huv
      have hu' : u % (3^r) = (3^r-1) := (Finset.mem_filter.mp hu).2
      have hv' : v % (3^r) = (3^r-1) := (Finset.mem_filter.mp hv).2
      change u / (3^r) = v / (3^r) at huv
      have h := Nat.mod_add_div u (3^r)
      rw [hu', huv, ← hv', Nat.mod_add_div] at h
      exact h.symm
  rw [Finset.card_range] at hc
  rw [mul_comm, ← he]
  exact Nat.mul_le_mul_left _ hc

/-- Every admissible word of depth q ≥ r contributes the full mass
    3^n across the chosen lifts alone. Only the lower bound is needed. -/
private theorem digit_fiber {s r n q : ℕ} (hq : q ≤ n) (hr : r ≤ q)
    (hs : s % (3^r) = (3^r-1)) :
    3^n ≤ ∑ v ∈ lifts r n, if s % 3^q = v % 3^q then 3^q else 0 := by
  let a := (3 : ℕ)^q
  let b := (3 : ℕ)^(n-q)
  let F := (lifts r n).filter (fun v => s % a = v % a)
  have ha : 0 < a := by unfold a; positivity
  have hp : a*b = 3^n := power_split hq
  have hd : (3^r) ∣ a := ⟨3^(q-r), (power_split hr).symm⟩
  have hc : (Finset.range b).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun i => s % a + a*i) ?_ ?_
    · intro i hi
      have h : i < b := Finset.mem_range.mp hi
      have he : (s % a + a*i) % a = s % a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt s ha)]
      change s % a + a*i ∈ (lifts r n).filter (fun v => s % a = v % a)
      unfold lifts
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, he.symm⟩
      · rw [← hp]
        have h₁ := Nat.mul_le_mul_left a (show i + 1 ≤ b from h)
        rw [mul_add, mul_one] at h₁
        have h₂ := Nat.mod_lt s ha
        omega
      · have hh := congrArg (fun x : ℕ => x % (3^r)) he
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

private theorem total_mass (s K : ℕ) :
    (runWords s K).card * 3^(2*K) ≤ ∑ v ∈ lifts (2*s) (2*K), fairMass (s+8) K v := by
  unfold fairMass
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ fairWords (s+8) K,
          if 2*s ≤ oddCount z (2*K) ∧ site z (2*K) % 3^(2*s) = 3^(2*s)-1 then 3^(2*K) else 0 := by
      unfold runWords
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      by_cases h : 2*s ≤ oddCount z (2*K) ∧ site z (2*K) % 3^(2*s) = 3^(2*s)-1
      · rw [if_pos h]
        have hq : oddCount z (2*K) ≤ 2*K := by
          simpa only [show oddCount z 0 = 0 by rfl, zero_add, Nat.sub_zero] using
            odd_lip z (show 0 ≤ 2*K by omega)
        exact digit_fiber hq h.1 h.2
      · rw [if_neg h]
        exact Nat.zero_le _

/-- Exact gain 3·9^s / (4·4^s) over the fair measure. -/
theorem amplify_run {s K : ℕ} (hs : 1 ≤ s) (hK : s ≤ K) :
    ∃ v : ℕ, v < 3^(2*K) ∧ v % 3^(2*s) = 3^(2*s)-1 ∧
      (3*3^(2*s))*4^K ≤ (4*4^s)*fairMass (s+8) K v := by
  let S := lifts (2*s) (2*K)
  have hr := run_count hs hK
  have h2 : 2*s ≤ 2*K := by omega
  have hc : S.card * 3^(2*s) ≤ 3^(2*K) := lifts_card h2
  have hm : 3^(2*s)-1 < (3:ℕ)^(2*s) := by
    have := (show 0 < (3:ℕ)^(2*s) by positivity)
    omega
  have hmem : 3^(2*s)-1 ∈ S := by
    unfold S lifts
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.mod_eq_of_lt hm⟩
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) h2)
  by_contra hn
  have hu (v : ℕ) (hv : v ∈ S) :
      (4*4^s)*fairMass (s+8) K v < (3*3^(2*s))*4^K := by
    unfold S lifts at hv
    obtain ⟨hv₁,hv₂⟩ := Finset.mem_filter.mp hv
    exact lt_of_not_ge (fun h => hn ⟨v, Finset.mem_range.mp hv₁, hv₂, h⟩)
  have hlt : (∑ v ∈ S, (4*4^s)*fairMass (s+8) K v) <
      ∑ _v ∈ S, (3*3^(2*s))*4^K :=
    Finset.sum_lt_sum (fun v hv => (hu v hv).le)
      ⟨3^(2*s)-1, hmem, hu _ hmem⟩
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
  refine (not_lt_of_ge ?_) hlt
  calc
    _ = 3*4^K * (S.card * 3^(2*s)) := by ring
    _ ≤ (4*4^s)*(runWords s K).card * 3^(2*K) := Nat.mul_le_mul hr hc
    _ = (4*4^s)*((runWords s K).card * 3^(2*K)) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (total_mass s K)

theorem run_unit {s v : ℕ} (hs : 1 ≤ s)
    (h : v % 3^(2*s) = 3^(2*s)-1) : v % 3 ≠ 0 := by
  have hd : 3 ∣ 3^(2*s) := by
    have he := power_split (n := 2*s) (q := 1) (by omega)
    rw [pow_one] at he
    exact ⟨3^(2*s-1),he.symm⟩
  have hh := congrArg (fun y : ℕ => y % 3) h
  change v % 3^(2*s) % 3 = (3^(2*s)-1) % 3 at hh
  rw [Nat.mod_mod_of_dvd v hd] at hh
  obtain ⟨t, ht⟩ := hd
  have hp : 0 < (3:ℕ)^(2*s) := by positivity
  omega

private theorem seed_double {K C W V f u : ℕ} (hc : 0 < C) (hW : 0 < W)
    (hf : 2*C*W ≤ f) (hu : V * f ≤ C * W * u) :
    (K+1+1) * V ≤ (K+1) * u := by
  have h : 2 * V ≤ u := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < C*W by positivity)
    calc
      _ = V * (2*C*W) := by ring
      _ ≤ V * f := Nat.mul_le_mul_left _ hf
      _ ≤ _ := hu
  calc
    _ ≤ ((K+1)*2) * V := Nat.mul_le_mul_right _ (by omega)
    _ = (K+1)*(2*V) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- Only residue digits through 2K are needed at the fixed cut.
    In particular the prefix threshold can be shared by all lifts. -/
theorem mass_at_fixed_cut {B e e₀ K : ℕ} (m d : ℕ)
    (he : 2^e % 3^(2*K) = 2^e₀ % 3^(2*K)) :
    mass e B m d K = mass e₀ B m d K := by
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
  have hs : words e B m d K = words e₀ B m d K := by
    apply Finset.ext
    intro z
    simp only [words, Finset.mem_filter, test, hr z]
  unfold mass
  rw [hs]

/-- If the run absorbs twice the prefix constant, the row comparison
    has coefficient one for the entire lifted residue class. -/
theorem run_class {s C J K : ℕ} (hs : 1 ≤ s) (hK : s ≤ K) (hJ : J ≤ K)
    (hc : 0 < C) (hgain : 2*C*(4*4^s) ≤ 3*3^(2*s))
    (hp : Prefix (s+8) C 1) (hv : Variation (s+8) 1 J) :
    ∃ v M : ℕ, v % 3 ≠ 0 ∧ v % 3^(2*s) = 3^(2*s)-1 ∧
      ∀ e : ℕ, 32 * cap (s+8) ≤ 2^e →
        2^e % 3^(2*K) = v % 3^(2*K) → AtOne e M := by
  obtain ⟨v, _, hres, hmass⟩ := amplify_run hs hK
  have hu := run_unit hs hres
  have hf : 2*C*4^K ≤ fairMass (s+8) K v := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4*4^s by positivity)
    calc
      _ = 2*C*(4*4^s)*4^K := by ring
      _ ≤ (3*3^(2*s))*4^K := Nat.mul_le_mul_right _ hgain
      _ ≤ _ := hmass
  obtain ⟨e₀,_,h₀⟩ := anchor_power v (2*K) 0 hu
  obtain ⟨M,hm⟩ := hp K (hs.trans hK) v e₀ hu h₀
  refine ⟨v,M+K+5,hu,hres,?_⟩
  intro e he heq m d hM hcentral
  have hd : d < m := by
    by_contra! hdm
    have h₁ := Nat.pow_le_pow_left hdm 2
    have h₂ := hcentral.2.1
    have h₃ := Nat.mul_lt_mul_of_pos_right (show 4 < m by omega)
      (show 0 < m by omega)
    rw [pow_two m] at h₁
    exact (not_lt_of_ge (h₁.trans h₂)) h₃
  have hu₀ := hm m d (by omega) hcentral
  rw [← mass_at_fixed_cut (B := s+8) m d (heq.trans h₀.symm)] at hu₀
  have hseed := seed_double (K := K) (W := 4^K) hc (by positivity) hf hu₀
  have htel : 4^m ≤ m * mass e (s+8) m d m := by
    refine telescope (K := K) (m := m) (A := 1) (V := 4^m)
      (fun k => m * mass e (s+8) m d k) (by omega) hseed ?_
    intro k hk hkm
    rw [one_mul (4^m)]
    exact drop_one (V := 4^m) (hv e m d k (by omega) hcentral (hJ.trans hk) hkm)
  calc
    _ ≤ m * mass e (s+8) m d m := htel
    _ ≤ m * (3^(m-d) * (rows e m d).card) :=
      Nat.mul_le_mul_left _ (terminal_mass hd he)
    _ = _ := (mul_assoc _ _ _).symm

/-- For 256 prescribed pairs the exact gain already covers twice
    the proven coarse prefix cost 4·2^256. -/
theorem gain_256 : 2*coarse*(4*4^256) ≤ 3*3^(2*256) := by
  unfold coarse
  rw [pow_mul (3 : ℕ) 2 256]
  decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
theorem at_one_class_of_variation {J K : ℕ} (hK : 256 ≤ K) (hJ : J ≤ K)
    (hv : Variation 264 1 J) :
    ∃ v M : ℕ, v % 3 ≠ 0 ∧ v % 3^512 = 3^512-1 ∧
      ∀ e : ℕ, 32 * cap 264 ≤ 2^e →
        2^e % 3^(2*K) = v % 3^(2*K) → AtOne e M :=
  run_class (s := 256) (C := coarse) (J := J) (K := K) (by decide)
    hK hJ (by unfold coarse; positivity) gain_256 (coarse_prefix 264) hv

/-- All sufficiently high lifts in one exponent progression have the
    same coefficient-one estimate and the same threshold M. -/
theorem progression_of_variation {J : ℕ} (hv : Variation 264 1 J) :
    ∃ M : ℕ, ∀ b : ℕ, ∃ e : ℕ, b ≤ e ∧
      ∀ t : ℕ, AtOne (e + t * (2 * 3^(2*(J+256)-1))) M := by
  obtain ⟨v,M,hu,_,h⟩ :=
    at_one_class_of_variation (K := J+256) (by omega) (by omega) hv
  refine ⟨M, ?_⟩
  intro b
  obtain ⟨e,he,hmod⟩ := anchor_power v (2*(J+256)) (32*cap 264 + 2^b) hu
  have hb : b ≤ e := by
    by_contra! he'
    have hle : (2 : ℕ)^e ≤ 2^b := Nat.pow_le_pow_right (by decide) he'.le
    have hc : 0 < 32 * cap 264 := by unfold cap; positivity
    omega
  refine ⟨e,hb,?_⟩
  intro t
  apply h
  · have h₀ := (Nat.le_add_right (32*cap 264) (2^b)).trans he
    exact h₀.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right e _))
  · exact (period_shift (n := 2*(J+256)) (by omega) e t).trans hmod

theorem local_mass_of_variation {J : ℕ} (hv : Variation 264 1 J) : LocalMass := by
  obtain ⟨v,M,hu,_,h⟩ :=
    at_one_class_of_variation (K := J+256) (by omega) (by omega) hv
  obtain ⟨e,he,hmod⟩ := anchor_power v (2*(J+256)) (32*cap 264) hu
  refine ⟨e,1,M,le_rfl,?_⟩
  intro m d hM hd
  rw [one_mul]
  exact h e he hmod m d hM hd

end CollatzNaturalClock.BX106f.LongRun
