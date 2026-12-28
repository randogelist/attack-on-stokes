import CollatzNaturalClock.NaturalClosure.Spine.Amplify
import CollatzNaturalClock.NaturalClosure.Spine.Survival

namespace CollatzNaturalClock.BX106f

open CollatzNaturalClock.BX106 CollatzNaturalClock.BX106a CollatzNaturalClock.BX106e

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A terminal run of r odd inputs forces the residue −1 in r ternary digits. -/
theorem odd_run {z n r : ℕ} (hr : r ≤ n) (h : suffix n z r = r) :
    3^r ∣ site z n + 1 := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hr' : r ≤ n := by omega
      have hl := odd_lip z (Nat.sub_le n r)
      unfold suffix at h
      rw [Nat.succ_sub_succ_eq_sub, oddCount] at h
      have ho : site z n % 2 = 1 := by omega
      have hs : suffix n z r = r := by unfold suffix; omega
      obtain ⟨t,ht⟩ := ih hr' hs
      have he : 2 * (site z (n+1) + 1) = 3 * (site z n + 1) := by
        change 2 * (shortcut (site z n) + 1) = _
        rw [shortcut, if_neg (show site z n % 2 ≠ 0 by omega)]
        omega
      have hc : Nat.Coprime (3^(r+1)) 2 :=
        (show Nat.Coprime 3 2 by decide).pow_left _
      refine hc.dvd_of_dvd_mul_left ⟨t, ?_⟩
      rw [he, ht, pow_succ' (3 : ℕ) r, mul_assoc]

/-- Test the eight prescribed bits and the upper barrier after those bits. -/
private def marked (k : ℕ) (u : ℕ → ℕ) : Prop :=
  u 8 = 8 ∧ ∀ i : ℕ, i ≤ k → 20 * u (2*(i+4)) ≤ 21*i + 320

private noncomputable def testMark (k : ℕ) (u : ℕ → ℕ) : ℕ := by
  classical
  exact if marked k u then 1 else 0

def pair11 (u : ℕ → ℕ) : ℕ → ℕ := push 1 (push 1 u)

def with11 (F : (ℕ → ℕ) → ℕ) (u : ℕ → ℕ) : ℕ := F (pair11 u)

theorem pair11_add (u : ℕ → ℕ) (i : ℕ) :
    pair11 u (2*(i+1)) = 2 + u (2*i) := by
  unfold pair11
  rw [show 2*(i+1) = 2*i+1+1 by omega, push, push]
  omega

private theorem four_add (u : ℕ → ℕ) (i : ℕ) :
    pair11 (pair11 (pair11 (pair11 u))) (2*(i+4)) = 8 + u (2*i) := by
  change pair11 (pair11 (pair11 (pair11 u))) (2*(i+1+1+1+1)) = _
  rw [pair11_add, pair11_add, pair11_add, pair11_add]
  omega

theorem branch_le (k : ℕ) (F : (ℕ → ℕ) → ℕ) :
    walk k (with11 F) ≤ walk (k+1) F := by
  rw [split_pair]
  exact Nat.le_add_left _ _

private theorem marked_lower (k : ℕ) :
    live 160 k ≤ walk (k+4) (testMark k) := by
  classical
  let F := testMark k
  have hh : live 160 k ≤ walk k (with11 (with11 (with11 (with11 F)))) := by
    unfold live walk
    apply Finset.sum_le_sum
    intro z _
    let u := suffix (2*k) z
    have hu : u 0 = 0 := by simp [u, suffix]
    change testBelow 160 k u ≤ testMark k (pair11 (pair11 (pair11 (pair11 u))))
    unfold testBelow testMark
    by_cases h : below 160 k u
    · have hmarked : marked k (pair11 (pair11 (pair11 (pair11 u)))) := by
        constructor
        · have he := four_add u 0
          change pair11 (pair11 (pair11 (pair11 u))) 8 = 8 + u 0 at he
          rw [he, hu, add_zero]
        · intro i hi
          rw [four_add]
          have := h i hi
          omega
      rw [if_pos h, if_pos hmarked]
    · rw [if_neg h]
      exact Nat.zero_le _
  exact hh.trans ((branch_le k (with11 (with11 (with11 F)))).trans
    ((branch_le (k+1) (with11 (with11 F))).trans
      ((branch_le (k+2) (with11 F)).trans (branch_le (k+3) F))))

private theorem marked_rich {k z : ℕ} (hz : z < 4^(k+4))
    (hm : marked k (suffix (2*(k+4)) z)) :
    z ∈ richWords (k+4) := by
  classical
  have ht := hm.1
  have h8 : 8 ≤ oddCount z (2*(k+4)) := by
    unfold suffix at ht
    omega
  have hu := unit_of_positive z (2*(k+4)) (by omega)
  have hd : 6561 ∣ site z (2*(k+4)) + 1 :=
    odd_run (by omega : 8 ≤ 2*(k+4)) ht
  have hv : site z (2*(k+4)) % 6561 = 6560 := by
    obtain ⟨t, ht'⟩ := hd
    cases t with
    | zero => omega
    | succ t =>
      have he : site z (2*(k+4)) = 6560 + 6561*t := by omega
      rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 6560 < 6561)]
  rw [richWords, Finset.mem_filter, fairWords, Finset.mem_filter, Finset.mem_range]
  refine ⟨⟨hz, ?_⟩, h8, hv⟩
  refine ⟨by omega,hu,?_⟩
  intro i hi
  rw [← suffix_pair]
  by_cases h : 4 ≤ i
  · have hh := hm.2 (i-4) (by omega)
    rw [Nat.sub_add_cancel h] at hh
    omega
  · have hl := odd_lip z (Nat.sub_le (2*(k+4)) (2*i))
    unfold suffix
    omega

private theorem marked_upper (k : ℕ) :
    walk (k+4) (testMark k) ≤ (richWords (k+4)).card := by
  classical
  let P := fun z => marked k (suffix (2*(k+4)) z)
  have he : walk (k+4) (testMark k) = ((Finset.range (4^(k+4))).filter P).card := by
    unfold walk testMark P
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [he]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hz
  exact marked_rich (Finset.mem_range.mp hr) hm

theorem live_three_quarters (k : ℕ) :
    3 * 4^k ≤ 4 * live 160 k := by
  have h := live_bound 160 k
  have he : (100/101 : ℝ)^160 ≤ 1/4 := by norm_num
  have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ (4 : ℝ)^k by positivity)
  have hq : (3 : ℝ) * 4^k ≤ 4 * (live 160 k : ℝ) := by linarith only [h, ht]
  exact_mod_cast hq

/-- For every cut K ≥ 4, the four forced pairs retain at least
    3·4^K / 1024 qualifying words. -/
theorem rich {K : ℕ} (hK : 4 ≤ K) : Rich K := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hK
  rw [hk, Nat.add_comm 4 k]
  unfold Rich
  have hh := (marked_lower k).trans (marked_upper k)
  calc
    _ = 256 * (3 * 4^k) := by rw [pow_add]; ring
    _ ≤ 256 * (4 * live 160 k) := Nat.mul_le_mul_left _ (live_three_quarters k)
    _ = 1024 * live 160 k := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

theorem progression_of_prefix_variation {J : ℕ}
    (hp : Prefix 12 13 J) (hv : Variation 12 1 J) :
    ∃ M : ℕ, ∀ b : ℕ, ∃ e : ℕ, b ≤ e ∧
      ∀ t : ℕ, AtOne (e + t * (2 * 3^(2*(J+4)-1))) M :=
  at_one_progression (J := J) (K := J+4) (by omega) (by omega)
    (rich (K := J+4) (by omega)) hp hv

theorem local_mass_of_prefix_variation {J : ℕ}
    (hp : Prefix 12 13 J) (hv : Variation 12 1 J) : LocalMass :=
  local_mass_one (J := J) (K := J+4) (by omega) (by omega)
    (rich (K := J+4) (by omega)) hp hv

end CollatzNaturalClock.BX106f
