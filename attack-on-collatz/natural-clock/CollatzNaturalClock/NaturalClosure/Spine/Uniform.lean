import CollatzNaturalClock.main

namespace CollatzNaturalClock.BX106g

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- After a free segment has ended at a power of two, every subsequent
    halving through the first hit preserves the number of odd inputs. -/
theorem after_halves {x a b : ℕ} (h : site x a = 2^b) (j : ℕ) (hj : j ≤ b) :
    site x (a+j) = 2^(b-j) ∧ oddCount x (a+j) = oddCount x a := by
  induction j with
  | zero => exact ⟨h, rfl⟩
  | succ j ih =>
    obtain ⟨hs,ho⟩ := ih (by omega)
    have he : site x (a+j) = 2 * 2^(b-(j+1)) := by
      rw [hs, show b-j = b-(j+1)+1 by omega, pow_succ']
    have hz : site x (a+j) % 2 = 0 := by rw [he]; omega
    change shortcut (site x (a+j)) = 2^(b-(j+1)) ∧
      oddCount x (a+j) + site x (a+j) % 2 = oddCount x a
    constructor
    · rw [shortcut, if_pos hz, he]
      omega
    · rw [hz, add_zero, ho]

/-- Row extension in §14.3. The starting integer is unchanged. -/
theorem extend_row {e n q t x : ℕ} (he : 1 ≤ e)
    (h : Row (e+2*t) n q x) : Row e (n+t) (q+t) x := by
  have hlen : 2*(n+t) = 2*n+2*t := by omega
  have hq : n+t-(q+t) = n-q := by omega
  have hr : 4^(n+t) * 2^e = 4^n * 2^(e+2*t) := by
    rw [pow_add (4 : ℕ) n t, pow_add (2 : ℕ) e (2*t),
      show (2:ℕ)^(2*t) = 4^t from pow_mul (2:ℕ) 2 t]
    ring
  obtain ⟨hs,ho⟩ := after_halves h.terminal (2*t) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen, hs, show e+2*t-2*t = e by omega]
  · rw [hlen, ho, h.odds, hq]
  · intro i hi
    by_cases hshort : i ≤ 2*n
    · exact h.high i hshort
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*n ≤ i by omega)
    have hsite := (after_halves h.terminal j (by omega)).1
    rw [hsite]
    exact lt_of_lt_of_le (show 1 < (2:ℕ)^1 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · intro i hi
    by_cases hshort : i ≤ 2*n
    · exact h.imbalance i hshort
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*n ≤ i by omega)
    rw [(after_halves h.terminal j (by omega)).2]
    exact (h.imbalance _ le_rfl).trans (by omega)
  · rw [hr, hq]
    exact h.lo
  · rw [hr, hq]
    exact h.hi

theorem extend_rows {e n q t : ℕ} (he : 1 ≤ e) :
    rows (e+2*t) n q ⊆ rows e (n+t) (q+t) := by
  intro x hx
  exact row_mem.mpr (extend_row he (row_mem.mp hx))

theorem no_zero_row (m d : ℕ) : rows 0 m d = ∅ := by
  apply Finset.ext
  intro x
  have hn : x ∉ rows 0 m d := by
    intro hx
    have h := row_mem.mp hx
    have hh := h.high (2*m) le_rfl
    rw [h.terminal, pow_zero] at hh
    exact (lt_irrefl _) hh
  simp [hn]

/-- Number of consecutive shifts required in one unit class. -/
def period (K : ℕ) : ℕ := 3^(2*K-1)

def factor (K : ℕ) : ℕ := 256 * 4^(period K+5)

private theorem four_period (j : ℕ) :
    ∃ z : ℕ, (4:ℕ)^(3^j) = 1 + 3^(j+1)*z := by
  induction j with
  | zero => exact ⟨1, by decide⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + 3*3^j*z^2 + 3*(3^j)^2*z^3, ?_⟩
    rw [pow_succ (3:ℕ) j, pow_mul (4:ℕ) (3^j) 3, hz,
      pow_succ (3:ℕ) (j+1), pow_succ (3:ℕ) j]
    ring

private theorem period_power {K : ℕ} (hK : 1 ≤ K) (l : ℕ) :
    ∃ z : ℕ, (2:ℕ)^(2*(period K*l)) = 1 + 3^(2*K)*z := by
  obtain ⟨a,ha⟩ := four_period (2*K-1)
  rw [show 2*K-1+1 = 2*K by omega] at ha
  change 4^(period K) = 1 + 3^(2*K)*a at ha
  rw [show (2:ℕ)^(2*(period K*l)) = 4^(period K*l) from pow_mul (2:ℕ) 2 _,
    pow_mul (4:ℕ) (period K) l, ha]
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w + a + 3^(2*K)*w*a, ?_⟩
    rw [pow_succ _ l, hw]
    ring

private theorem two_mod_three (e : ℕ) : (2:ℕ)^e % 3 = e%2 + 1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ (2 : ℕ) e, Nat.mul_mod, ih]
    change ((e%2+1)*2)%3 = (e+1)%2+1
    rcases (show e%2 = 0 ∨ e%2 = 1 by omega) with he | he
    · rw [he, show (e+1)%2 = 1 by omega] <;> decide
    · rw [he, show (e+1)%2 = 0 by omega] <;> decide

/-- Shift a prescribed exponent into a prescribed residue of the same
    parity class. The bound is independent of the initial exponent. -/
theorem bounded_shift {K : ℕ} (hK : 1 ≤ K) {e w : ℕ}
    (hw : w % 3 = (2:ℕ)^e % 3) :
    ∃ t : ℕ, 6 ≤ t ∧ t ≤ period K+5 ∧
      (2:ℕ)^(e+2*t) % 3^(2*K) = w % 3^(2*K) := by
  have hv : w % 3 ≠ 0 := by rw [hw, two_mod_three]; omega
  obtain ⟨f,hf,hc⟩ := BX106.anchor_power w (2*K) (2^(e+12)) hv
  have hfe : e+12 ≤ f := by
    by_contra! h
    have hh : (2:ℕ)^(f+1) ≤ 2^(e+12) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ (2:ℕ) f] at hh
    have hp : 0 < (2:ℕ)^f := by positivity
    omega
  have hpar : f%2 = e%2 := by
    have hd : 3 ∣ (3:ℕ)^(2*K) := dvd_pow_self 3 (by omega)
    have h := congrArg (fun z : ℕ => z%3) hc
    simp only [Nat.mod_mod_of_dvd _ hd] at h
    rw [hw, two_mod_three, two_mod_three] at h
    omega
  let q := (f-(e+12))/2
  have hq : f = e+12+2*q := by unfold q; omega
  let t := 6 + q % period K
  have hp : 0 < period K := by unfold period; positivity
  have ht := Nat.mod_lt q hp
  refine ⟨t, by unfold t; omega, by unfold t; omega, ?_⟩
  have hf' : f = (e+2*t) + 2*(period K * (q / period K)) := by
    have hh := Nat.mod_add_div q (period K)
    unfold t
    omega
  obtain ⟨z,hz⟩ := period_power hK (q / period K)
  have he : (2:ℕ)^f = 2^(e+2*t) + 3^(2*K)*(2^(e+2*t)*z) := by
    rw [hf', pow_add (2:ℕ) (e+2*t), hz]
    ring
  rw [he, Nat.add_mul_mod_self_left] at hc
  exact hc

/-- Two favorable residues, with a shifted terminal bound in each class.
    The variables m,d refer to the original row before taking the tail. -/
def ShiftedMassWith (A K M : ℕ) : Prop :=
  ∀ i : ℕ, i = 1 ∨ i = 2 → ∃ w : ℕ, w%3 = i ∧
    ∀ e t m d : ℕ, 2^e % 3^(2*K) = w % 3^(2*K) →
      6 ≤ t → t ≤ period K+5 → M ≤ m → Central m d →
      4^(m-t) ≤ A*m*BX106.mass e 0 (m-t) (d-t) (m-t)

abbrev ShiftedMass (K M : ℕ) : Prop := ShiftedMassWith 256 K M

/-- One constant and one onset for all positive exponents. -/
def UniformRows (A M : ℕ) : Prop :=
  ∀ e m d : ℕ, 1 ≤ e → M ≤ m → Central m d →
    4^m ≤ A*m*3^(m-d)*(rows e m d).card

private theorem central_lt {m d : ℕ} (hm : 4 < m) (hc : Central m d) : d < m := by
  by_contra! h
  have hh := Nat.pow_le_pow_left h 2
  rw [pow_two m] at hh
  exact (not_lt_of_ge (hh.trans hc.2.1))
    (Nat.mul_lt_mul_of_pos_right hm (by omega))

private theorem shift_le {m d L : ℕ} (h : 16*L^2 ≤ m) (hc : Central m d) : L ≤ d := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  exact Nat.le_of_mul_le_mul_left (h.trans hc.2.2) (by decide)

/-- NC22 from NC23. Reduction to the two classes, the bounded choice of
    shift and all changes in cardinality are independent of mixing. -/
theorem uniform_rows_with {A K M : ℕ} (hK : 1 ≤ K) (hM : 4 < M)
    (hsize : 16*(period K+5)^2 ≤ M) (h : ShiftedMassWith A K M) :
    UniformRows (A * 4^(period K+5)) M := by
  intro e m d he hm hc
  have hi : (2:ℕ)^e % 3 = 1 ∨ (2:ℕ)^e % 3 = 2 := by rw [two_mod_three]; omega
  obtain ⟨w,hw,hmass⟩ := h _ hi
  obtain ⟨t,ht,ht',hcon⟩ := bounded_shift hK hw
  have htd := ht'.trans (shift_le (hsize.trans hm) hc)
  have hdm := central_lt (hM.trans_le hm) hc
  have htm := htd.trans hdm.le
  have hlarge : 32 * BX106.cap 0 ≤ 2^(e+2*t) :=
    (show 32 * BX106.cap 0 ≤ (2:ℕ)^13 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := hmass (e+2*t) t m d hcon ht ht' hm hc
  have hu := BX106.terminal_mass (d := d-t) (m := m-t) (by omega) hlarge
  have hsub := extend_rows (n := m-t) (q := d-t) (t := t) he
  rw [Nat.sub_add_cancel htm, Nat.sub_add_cancel htd] at hsub
  rw [show m-t-(d-t) = m-d by omega] at hu
  have hcount := hu.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  calc
    _ = 4^(m-t) * 4^t := by rw [← pow_add, Nat.sub_add_cancel htm]
    _ ≤ A*m*(3^(m-d)*(rows e m d).card) * 4^(period K+5) :=
      Nat.mul_le_mul (hs.trans (Nat.mul_le_mul_left _ hcount))
        (Nat.pow_le_pow_right (by decide) ht')
    _ = _ := by ring

theorem uniform_rows {K M : ℕ} (hK : 1 ≤ K) (hM : 4 < M)
    (hsize : 16*(period K+5)^2 ≤ M) (h : ShiftedMass K M) :
    UniformRows (factor K) M :=
  uniform_rows_with hK hM hsize h

theorem local_mass_with {A M : ℕ} (ha : 0 < A) (h : UniformRows A M) : LocalMass :=
  ⟨1, A, M, ha, fun m d hm hc => h 1 m d le_rfl hm hc⟩

theorem local_mass {K M : ℕ} (h : UniformRows (factor K) M) : LocalMass := by
  have ha : 0 < factor K := by unfold factor; positivity
  exact local_mass_with ha h

theorem frozen {K M : ℕ} (h : UniformRows (factor K) M) : RealTarget :=
  FROM_LOCAL_MASS (local_mass h)

open CollatzNaturalClock.BX106

def FairClasses (K : ℕ) : Prop :=
  ∀ i : ℕ, i = 1 ∨ i = 2 → ∃ w : ℕ, w%3 = i ∧ 3*4^K ≤ 52*fairMass 0 K w

/-- Shifted fixed-cut comparison. The normalization uses the original
    length m. The displacement d-t may leave the central band at m-t. -/
def ShiftedPrefixWith (C K M : ℕ) : Prop :=
  ∀ w e t m d : ℕ, w % 3 ≠ 0 → 2^e % 3^(2*K) = w % 3^(2*K) →
    6 ≤ t → t ≤ period K+5 → M ≤ m → Central m d →
      4^(m-t) * fairMass 0 K w ≤ C * 4^K * (m * mass e 0 (m-t) (d-t) K)

abbrev ShiftedPrefix (K M : ℕ) : Prop := ShiftedPrefixWith 13 K M

/-- The zero-intercept one-sided instance of NC14 without centrality. -/
def AllVariation (K : ℕ) : Prop :=
  ∀ e n q k : ℕ, q ≤ n → K ≤ k → k < n →
    (k+1)*((k+1)*(k+2))*(n * mass e 0 n q k) ≤
      (k+1)*((k+1)*(k+2))*(n * mass e 0 n q (k+1)) + 4^n

private theorem seed {A C K V u W F : ℕ} (hK : 511 ≤ K) (hA : 18*C ≤ A)
    (hW : 0 < W) (hf : 3*W ≤ 52*F) (hu : V*F ≤ C*W*u) :
    (K+1+1)*V ≤ (K+1)*(A*u) := by
  have h : 3*V ≤ 52*C*u := by
    refine Nat.le_of_mul_le_mul_left ?_ hW
    have hh := Nat.mul_le_mul_right V hf
    linarith only [hh, hu]
  have h₁ := Nat.mul_le_mul_left (K+1+1) h
  have h₂ := Nat.mul_le_mul_right (C*u) (show 52*(K+1+1) ≤ 54*(K+1) by omega)
  have h₃ := Nat.mul_le_mul_right ((K+1)*u) hA
  linarith only [h₁, h₂, h₃]

private theorem scaled_loss {A n m k u w V : ℕ} (hm : m ≤ 2*n) (hk : 2*A ≤ k+1)
    (h : (k+1)*((k+1)*(k+2))*(n*u) ≤ (k+1)*((k+1)*(k+2))*(n*w)+V) :
    (k+1)*(k+2)*(A*(m*u)) ≤ (k+1)*(k+2)*(A*(m*w)) + 1*V := by
  have hmn : A*m ≤ (k+1)*n := by
    calc
      _ ≤ A*(2*n) := Nat.mul_le_mul_left _ hm
      _ = 2*A*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  by_cases huw : u ≤ w
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ huw))).trans
      (Nat.le_add_right _ _)
  · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show w ≤ u by omega)
    rw [hb] at h ⊢
    have hh := Nat.mul_le_mul_right ((k+1)*(k+2)*b) hmn
    linarith only [hh, h]

/-- NC23 after clearing all denominators. Only the two class representatives
    at the fixed depth K and the unconditioned cubic loss are needed. -/
theorem shifted_mass_with {A C K M : ℕ} (hK : 511 ≤ K) (hA : 18*C ≤ A)
    (hAK : 2*A ≤ K+1)
    (hsize : 16*(K+period K+5)^2 ≤ M)
    (hf : FairClasses K) (hp : ShiftedPrefixWith C K M) (hv : AllVariation K) :
    ShiftedMassWith A K M := by
  intro i hi
  obtain ⟨w,hw,hfair⟩ := hf i hi
  refine ⟨w,hw,?_⟩
  intro e t m d hcon ht ht' hm hc
  have hcut := shift_le (hsize.trans hm) hc
  have hdm : d ≤ m := hc.1
  have hK' : K ≤ m-t := by omega
  have hsmall : m ≤ 2*(m-t) := by
    have h₁ : 1 ≤ K+period K+5 := by omega
    have h₂ := Nat.mul_le_mul_right (K+period K+5) h₁
    rw [one_mul, ← pow_two] at h₂
    have h₃ := (Nat.mul_le_mul_left 16 h₂).trans (hsize.trans hm)
    omega
  have hseed := seed (K := K) hK hA (show 0 < (4:ℕ)^K by positivity) hfair
    (hp w e t m d (by omega) hcon ht ht' hm hc)
  have h := BX106.telescope (K := K) (m := m-t) (A := 1) (V := 4^(m-t))
    (fun k => A * (m * mass e 0 (m-t) (d-t) k)) hK' hseed
    (fun k hk hkn => scaled_loss (A := A) hsmall (hAK.trans (Nat.succ_le_succ hk))
      (hv e (m-t) (d-t) k (by omega) hk hkn))
  simpa only [mul_assoc] using h

theorem shifted_mass {K M : ℕ} (hK : 511 ≤ K)
    (hsize : 16*(K+period K+5)^2 ≤ M)
    (hf : FairClasses K) (hp : ShiftedPrefix K M) (hv : AllVariation K) :
    ShiftedMass K M :=
  shifted_mass_with (A := 256) (C := 13) hK (by decide) (by omega) hsize hf hp hv

theorem uniform_of_estimates_with {A C K M : ℕ} (hK : 511 ≤ K) (hA : 18*C ≤ A)
    (hAK : 2*A ≤ K+1)
    (hsize : 16*(K+period K+5)^2 ≤ M)
    (hf : FairClasses K) (hp : ShiftedPrefixWith C K M) (hv : AllVariation K) :
    UniformRows (A * 4^(period K+5)) M := by
  have hs : 16*(period K+5)^2 ≤ M :=
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega : period K+5 ≤ K+period K+5) 2)).trans hsize
  have hM : 4 < M :=
    lt_of_lt_of_le (by decide : 4 < 16*(5:ℕ)^2)
      ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega : 5 ≤ period K+5) 2)).trans hs)
  exact uniform_rows_with (by omega) hM hs (shifted_mass_with hK hA hAK hsize hf hp hv)

theorem uniform_of_estimates {K M : ℕ} (hK : 511 ≤ K)
    (hsize : 16*(K+period K+5)^2 ≤ M)
    (hf : FairClasses K) (hp : ShiftedPrefix K M) (hv : AllVariation K) :
    UniformRows (factor K) M :=
  uniform_of_estimates_with (A := 256) (C := 13) hK (by decide) (by omega) hsize hf hp hv

/-- The two last shortcut bits can be prescribed by choosing one of the
    four dyadic lifts. Their residue is 1 or 2 modulo 4. -/
private theorem choose_lift (a q i : ℕ) (hi : i = 1 ∨ i = 2) :
    ∃ t : ℕ, t < 4 ∧ (a + 3^q*t)%4 = i := by
  have hq : (3:ℕ)^q % 4 = 1 ∨ (3:ℕ)^q % 4 = 3 := by
    induction q with
    | zero => decide
    | succ q ih =>
      rw [pow_succ (3:ℕ) q, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  rcases hq with h | h
  · let t := (i+3*a)%4
    have ht : t < 4 := Nat.mod_lt _ (by decide)
    refine ⟨t,ht,?_⟩
    rw [Nat.add_mod, Nat.mul_mod, h, Nat.mod_eq_of_lt ht]
    unfold t
    omega
  · let t := (a+3*i)%4
    have ht : t < 4 := Nat.mod_lt _ (by decide)
    refine ⟨t,ht,?_⟩
    rw [Nat.add_mod, Nat.mul_mod, h, Nat.mod_eq_of_lt ht]
    unfold t
    omega

private theorem last_pair {u i : ℕ} (hi : i = 1 ∨ i = 2) (hu : u % 4 = i) :
    u % 2 + shortcut u % 2 = 1 ∧ shortcut (shortcut u) % 3 = i := by
  have h := Nat.mod_add_div u 4
  rcases hi with rfl | rfl
  · have h₀ : u % 2 ≠ 0 := by omega
    have h₁ : shortcut u = (3*u+1)/2 := by rw [shortcut, if_neg h₀]
    have h₂ : shortcut u % 2 = 0 := by rw [h₁]; omega
    have h₃ : shortcut (shortcut u) = shortcut u / 2 := if_pos h₂
    rw [h₃,h₁]
    omega
  · have h₀ : u % 2 = 0 := by omega
    have h₁ : shortcut u = u/2 := by rw [shortcut, if_pos h₀]
    have h₂ : shortcut u % 2 ≠ 0 := by rw [h₁]; omega
    have h₃ : shortcut (shortcut u) = (3*shortcut u+1)/2 := if_neg h₂
    rw [h₃,h₁]
    omega

noncomputable def classWords (K i : ℕ) : Finset ℕ :=
  (fairWords 0 K).filter (fun z => site z (2*K) % 3 = i)

/-- Appending either mixed pair keeps the upper barrier. The old
    truncated test suffices because the truncation advances by at most one. -/
theorem append_pair {k i : ℕ} (hi : i = 1 ∨ i = 2) :
    (fairWords 0 k).card ≤ (classWords (k+1) i).card := by
  classical
  apply Finset.card_le_card_of_surjOn (fun y => y % 4^k)
  intro z hz
  change z ∈ fairWords 0 k at hz
  rw [fairWords, Finset.mem_filter, Finset.mem_range] at hz
  obtain ⟨t,ht,htest⟩ := choose_lift (site z (2*k)) (oddCount z (2*k)) i hi
  let y := z + 2^(2*k)*t
  have hpre (j : ℕ) (hj : j ≤ 2*k) : oddCount y j = oddCount z j :=
    (lift_sites z t (2*k) hj).1
  have hu : site y (2*k) % 4 = i := by
    unfold y
    rw [(lift_sites z t (2*k) (i := 2*k) le_rfl).2, Nat.sub_self, pow_zero, one_mul]
    exact htest
  obtain ⟨hpair,hs⟩ := last_pair hi hu
  have hs' : site y (2*(k+1)) % 3 = i := by
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    exact hs
  have ho : oddCount y (2*(k+1)) = oddCount z (2*k) + 1 := by
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    change oddCount y (2*k) + site y (2*k) % 2 + shortcut (site y (2*k)) % 2 = _
    rw [hpre (2*k) le_rfl, add_assoc, hpair]
  have hy : y = z + 4^k*t := by
    unfold y
    rw [show (2:ℕ)^(2*k) = 4^k from pow_mul (2:ℕ) 2 k]
  have hlim : y < 4^(k+1) := by
    rw [hy, pow_succ (4:ℕ) k]
    have := Nat.mul_le_mul_left (4^k) (show t ≤ 3 by omega)
    have hz' := hz.1
    omega
  refine ⟨y, ?_, ?_⟩
  · change y ∈ classWords (k+1) i
    rw [classWords, Finset.mem_filter, fairWords, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨hlim, ?_⟩,hs'⟩
    refine ⟨by rw [ho]; exact Nat.succ_pos _, by rw [hs']; omega, ?_⟩
    intro j hj
    cases j with
    | zero => simp [tailOnes]
    | succ j =>
      have h := hz.2.2.2 j (by omega)
      have hh := hpre (2*(k-j)) (by omega)
      have hle := odd_mono z (show 2*(k-j) ≤ 2*k by omega)
      unfold tailOnes at h ⊢
      rw [ho, Nat.succ_sub_succ_eq_sub, hh]
      omega
  · change y % 4^k = z
    rw [hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz.1]

private def unitsAt (n i : ℕ) : Finset ℕ :=
  (Finset.range (3^n)).filter (fun v => v%3 = i)

private theorem units_card {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (unitsAt n i).card * 3 ≤ 3^n := by
  have he : (3:ℕ) * 3^(n-1) = 3^n := by
    rw [← pow_succ' (3:ℕ) (n-1), Nat.sub_add_cancel hn]
  have hc : (unitsAt n i).card ≤ (Finset.range (3^(n-1))).card := by
    refine Finset.card_le_card_of_injOn (fun v => v / 3) ?_ ?_
    · intro v hv
      have hv' := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      refine Finset.mem_range.mpr ?_
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      rw [mul_comm, he]
      exact hv'
    · intro u hu v hv huv
      have hu' : u % 3 = i := (Finset.mem_filter.mp hu).2
      have hv' : v % 3 = i := (Finset.mem_filter.mp hv).2
      change u / 3 = v / 3 at huv
      have h := Nat.mod_add_div u 3
      rw [hu', huv, ← hv', Nat.mod_add_div] at h
      exact h.symm
  rw [Finset.card_range] at hc
  rw [mul_comm, ← he]
  exact Nat.mul_le_mul_left _ hc

private theorem unit_fiber {s n q i : ℕ} (hq : q ≤ n) (h1 : 0 < q)
    (hs : s % 3 = i) :
    3^n ≤ ∑ v ∈ unitsAt n i, if s % 3^q = v % 3^q then 3^q else 0 := by
  let a := (3 : ℕ)^q
  let b := (3 : ℕ)^(n-q)
  let F := (unitsAt n i).filter (fun v => s % a = v % a)
  have ha : 0 < a := by unfold a; positivity
  have hp : a*b = 3^n := by
    unfold a b
    rw [← pow_add, Nat.add_sub_of_le hq]
  have hd : 3 ∣ a := dvd_pow_self 3 h1.ne'
  have hc : (Finset.range b).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun j => s % a + a*j) ?_ ?_
    · intro j hj
      have h : j < b := Finset.mem_range.mp hj
      have he : (s % a + a*j) % a = s % a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt s ha)]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, he.symm⟩
      · change s % a + a*j < 3^n
        rw [← hp]
        have h₁ := Nat.mul_le_mul_left a (show j + 1 ≤ b from h)
        rw [mul_add, mul_one] at h₁
        have h₂ := Nat.mod_lt s ha
        omega
      · have hh := congrArg (fun x : ℕ => x % 3) he
        simp only [Nat.mod_mod_of_dvd _ hd] at hh
        exact hh.trans hs
    · intro x _ y _ he
      change s % a + a*x = s % a + a*y at he
      exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel he)
  rw [Finset.card_range] at hc
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  change 3^n ≤ F.card * a
  calc
    _ = b*a := by rw [mul_comm b a, hp]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private theorem class_total (K i : ℕ) :
    (classWords K i).card * 3^(2*K) ≤ ∑ v ∈ unitsAt (2*K) i, fairMass 0 K v := by
  classical
  unfold fairMass
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ fairWords 0 K,
          if site z (2*K) % 3 = i then 3^(2*K) else 0 := by
      unfold classWords
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases h : site z (2*K) % 3 = i
      · rw [if_pos h]
        have hq : oddCount z (2*K) ≤ 2*K := by
          simpa only [show oddCount z 0 = 0 by rfl, zero_add, Nat.sub_zero] using
            odd_lip z (show 0 ≤ 2*K by omega)
        rw [fairWords, Finset.mem_filter] at hz
        exact unit_fiber hq hz.2.1 h
      · rw [if_neg h]
        exact Nat.zero_le _

/-- §14.1 from a single fair survival count at the preceding cut. -/
theorem fair_classes {k : ℕ} (h : 4^k ≤ 13 * (fairWords 0 k).card) :
    FairClasses (k+1) := by
  intro i hi
  let K := k+1
  let S := unitsAt (2*K) i
  have hn : 1 ≤ 2*K := by unfold K; omega
  have hc : S.card * 3 ≤ 3^(2*K) := units_card hn i
  have hmem : i ∈ S := by
    have hi' : i < 3 := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.mod_eq_of_lt hi'⟩
    have hp : (3:ℕ)^1 ≤ 3^(2*K) := Nat.pow_le_pow_right (by decide) hn
    exact lt_of_lt_of_le hi' hp
  have hcount : 4^K ≤ 52 * (classWords K i).card := by
    have hh := append_pair (k := k) hi
    unfold K
    rw [pow_succ (4:ℕ) k]
    omega
  change ∃ w : ℕ, w%3 = i ∧ 3*4^K ≤ 52*fairMass 0 K w
  by_contra hnone
  have hu (v : ℕ) (hv : v ∈ S) : 52*fairMass 0 K v < 3*4^K :=
    lt_of_not_ge (fun hge => hnone ⟨v,(Finset.mem_filter.mp hv).2,hge⟩)
  have hlt : (∑ v ∈ S, 52 * fairMass 0 K v) < ∑ _v ∈ S, 3 * 4^K :=
    Finset.sum_lt_sum (fun v hv => (hu v hv).le) ⟨i,hmem,hu i hmem⟩
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
  refine (not_lt_of_ge ?_) hlt
  calc
    _ = 4^K * (S.card * 3) := by ring
    _ ≤ 52 * (classWords K i).card * 3^(2*K) := Nat.mul_le_mul hcount hc
    _ = 52 * ((classWords K i).card * 3^(2*K)) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (class_total K i)

/-- NC22 using only the preceding fair count, shifted prefix comparison,
    and variation uniform in the displacement. -/
theorem nc22 {K M : ℕ} (hK : 511 ≤ K)
    (hsize : 16*(K+period K+5)^2 ≤ M)
    (hs : 4^(K-1) ≤ 13 * (fairWords 0 (K-1)).card)
    (hp : ShiftedPrefix K M) (hv : AllVariation K) :
    UniformRows (factor K) M := by
  have hf := fair_classes hs
  rw [show K-1+1 = K by omega] at hf
  exact uniform_of_estimates hK hsize hf hp hv

/-- M(K + T + 5) in §14. -/
def onset (K : ℕ) : ℕ := (10^6 * (K + period K + 5 + 1))^2

theorem onset_bound (K : ℕ) : 16*(K+period K+5)^2 ≤ onset K := by
  let q := K+period K+5
  have h : 4*q ≤ 10^6*(q+1) :=
    Nat.mul_le_mul (by decide) (Nat.le_succ q)
  have hh := Nat.pow_le_pow_left h 2
  rw [mul_pow (4:ℕ) q 2] at hh
  exact hh

theorem nc22_at_onset {K : ℕ} (hK : 511 ≤ K) (hs : Survival 0 13 5)
    (hp : ShiftedPrefix K (onset K)) (hv : AllVariation K) :
    UniformRows (factor K) (onset K) :=
  nc22 hK (onset_bound K) (hs (K-1) (by omega)) hp hv

/-- NC22 with a variable prefix constant. The same fair count suffices.
    The cutoff absorbs the loss of rescaling the variation by 32 C. -/
theorem nc22_with {C K M : ℕ} (hC : 13 ≤ C) (hK : 64*C ≤ K+1)
    (hsize : 16*(K+period K+5)^2 ≤ M) (hs : Survival 0 13 5)
    (hp : ShiftedPrefixWith C K M) (hv : AllVariation K) :
    UniformRows (32*C * 4^(period K+5)) M := by
  have hf := fair_classes (hs (K-1) (by omega))
  rw [show K-1+1 = K by omega] at hf
  exact uniform_of_estimates_with (A := 32*C) (C := C) (by omega) (by omega)
    (by omega) hsize hf hp hv

theorem nc22_coarse {K : ℕ} (hK : 64*(4*2^256) ≤ K+1) (hs : Survival 0 13 5)
    (hp : ShiftedPrefixWith (4*2^256) K (onset K)) (hv : AllVariation K) :
    UniformRows (32*(4*2^256) * 4^(period K+5)) (onset K) :=
  nc22_with (C := 4*2^256) (by decide) hK (onset_bound K) hs hp hv

theorem local_mass_coarse {K : ℕ} (hK : 64*(4*2^256) ≤ K+1) (hs : Survival 0 13 5)
    (hp : ShiftedPrefixWith (4*2^256) K (onset K)) (hv : AllVariation K) : LocalMass :=
  local_mass_with (A := 32*(4*2^256) * 4^(period K+5)) (by positivity)
    (nc22_coarse hK hs hp hv)

end CollatzNaturalClock.BX106g
