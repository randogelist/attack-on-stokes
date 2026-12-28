import CollatzNaturalClock.NaturalClosure.Spine.LongRun

namespace CollatzNaturalClock.BX106f

open CollatzNaturalClock.BX106 CollatzNaturalClock.BX106e
open CollatzNaturalClock.BX106f.LongRun

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Integer part of 3·3^512 / (4·4^256·coarse). -/
def gain : ℕ := 2333710706188

def start (K : ℕ) : ℕ := (10^6*(K+1))^2

theorem gain_exact :
    gain*coarse*(4*4^256) ≤ 3*3^(2*256) ∧
      3*3^(2*256) < (gain+1)*coarse*(4*4^256) := by
  unfold gain coarse
  rw [pow_mul (3 : ℕ) 2 256]
  decide

set_option exponentiation.threshold 512 in
set_option maxRecDepth 4096 in
/-- No Fourier or variation premise. The same unit cylinder works for
    every large row and every exponent in that cylinder at this fixed cut. -/
theorem seed_cylinder {K : ℕ} (hK : 256 ≤ K) :
    ∃ v : ℕ, v < 3^(2*K) ∧ v%3 ≠ 0 ∧ v%3^512 = 3^512-1 ∧
    ∀ e m d : ℕ, 2^e % 3^(2*K) = v % 3^(2*K) → start K ≤ m → Central m d →
      gain * 4^m ≤ m * mass e 264 m d K := by
  obtain ⟨v,hv,hr,hmass⟩ := amplify_run (s := 256) (by decide) hK
  have hf : gain*coarse*4^K ≤ fairMass 264 K v := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4*4^256 by positivity)
    calc
      _ = gain*coarse*(4*4^256)*4^K := by ring
      _ ≤ (3*3^(2*256))*4^K := Nat.mul_le_mul_right _ gain_exact.1
      _ ≤ _ := hmass
  refine ⟨v,hv,run_unit (s := 256) (by decide) hr,hr,?_⟩
  intro e m d he hm hc
  have hp := shifted_compare (m := m) (t := 0) (k := K) (B := 264) (d := d)
    coarse_completion (by omega) hm hc he
  simp only [Nat.sub_zero] at hp
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < coarse*4^K by unfold coarse; positivity)
  calc
    _ = 4^m * (gain*coarse*4^K) := by ring
    _ ≤ 4^m * fairMass 264 K v := Nat.mul_le_mul_left _ hf
    _ ≤ _ := hp

/-- A single anchor can be fixed before m or d is known. -/
def Seed (K e : ℕ) : Prop :=
  32*cap 264 ≤ 2^e ∧ ∀ m d : ℕ, start K ≤ m → Central m d →
    gain * 4^m ≤ m * mass e 264 m d K

theorem seed_exists {K : ℕ} (hK : 256 ≤ K) : ∃ e : ℕ, Seed K e := by
  obtain ⟨v,_,hu,_,h⟩ := seed_cylinder hK
  obtain ⟨e,he,hv⟩ := anchor_power v (2*K) (32*cap 264) hu
  exact ⟨e,he,fun m d => h e m d hv⟩

/-- Total downward movement. Natural subtraction discards upward changes. -/
noncomputable def loss (K e m d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m-K),
    (m * mass e 264 m d (K+i) - m * mass e 264 m d (K+i+1))

theorem loss_telescope (u : ℕ → ℕ) (K n : ℕ) :
    u K ≤ u (K+n) + ∑ i ∈ Finset.range n, (u (K+i) - u (K+i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc K n 1]
    omega

/-- This alternative premise needs no rate at individual cuts, and
    controls only one anchor. It is not asserted here. -/
def LossBudget (K e : ℕ) : Prop :=
  ∃ M : ℕ, ∀ m d : ℕ, M ≤ m → Central m d → loss K e m d ≤ (gain-1)*4^m

theorem at_one_of_budget {K e : ℕ} (hs : Seed K e) (hb : LossBudget K e) :
    ∃ M : ℕ, AtOne e M := by
  obtain ⟨M,h⟩ := hb
  refine ⟨M + start K + K + 5,?_⟩
  intro m d hm hc
  have hd : d < m := by
    by_contra! hdm
    have hu := (Nat.pow_le_pow_left hdm 2).trans hc.2.1
    rw [pow_two m] at hu
    exact (not_lt_of_ge hu) (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hl := loss_telescope (fun k => m * mass e 264 m d k) K (m-K)
  rw [Nat.add_sub_of_le (show K ≤ m by omega)] at hl
  change m * mass e 264 m d K ≤ m * mass e 264 m d m + loss K e m d at hl
  have hm₀ := hs.2 m d (by omega) hc
  have hb₀ := h m d (by omega) hc
  have ht : 4^m ≤ m * mass e 264 m d m := by
    have he : gain = gain-1+1 := by unfold gain; decide
    rw [he,add_mul,one_mul] at hm₀
    omega
  rw [mul_assoc]
  exact ht.trans (Nat.mul_le_mul_left _ (terminal_mass hd hs.1))

theorem frozen_of_budget {K e : ℕ} (hs : Seed K e) (hb : LossBudget K e) :
    RealTarget := by
  obtain ⟨M,h⟩ := at_one_of_budget hs hb
  apply FROM_LOCAL_MASS
  refine ⟨e,1,M,le_rfl,?_⟩
  intro m d hm hd
  rw [one_mul]
  exact h m d hm hd

end CollatzNaturalClock.BX106f
