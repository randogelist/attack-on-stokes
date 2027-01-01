import CollatzDeltaOne.BitwiseVisits.Spine.Base
import CollatzDeltaOne.BitwiseVisits.Spine.Payment

/-! Indexed terminals, reciprocal mass, and both density conversions.
The same numerical terminal can have multiple indices. The non-overlap
bound concerns the decoded starts and is an explicit hypothesis. -/
namespace CollatzDeltaOne.BitwiseVisits.Projection
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 120000

def Lower (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, a - ε ≤ f n

theorem lower_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i, Lower (f i) (a i)) :
    Lower (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall fun _ => by simp [hε.le]
  | @insert i s hi ih =>
    intro ε hε
    filter_upwards [h i (ε/2) (half_pos hε), ih (ε/2) (half_pos hε)] with n hx hy
    simp only [sum_insert hi]
    linarith only [hx, hy]

/-- Every index supplies its own asymptotic contribution.
The payment hypothesis is (12) in normalized terminal units.
The visit hypothesis is (4) after reciprocal recovery. -/
structure Supply (target : ℕ → ℝ) where
  size : ℕ
  terminal : Fin size → ℕ
  high : ∀ i, 2^72095 ≤ terminal i
  contribution : Fin size → ℕ → ℝ
  payment : source.val ≤ ∑ i, 1 / ((2:ℝ)^120 * terminal i)
  visit : ∀ i, Lower (contribution i)
    (room.val * (1 / ((2:ℝ)^120 * terminal i)))
  packing : ∀ᶠ n : ℕ in atTop, (∑ i, contribution i n) ≤ target n

theorem supply_lower {target : ℕ → ℝ} (a : Supply target) : Lower target mass.val := by
  have hr := Ratio.pos room (by decide +kernel) (by decide +kernel)
  have he := mul_le_mul_of_nonneg_left a.payment hr.le
  rw [Finset.mul_sum] at he
  intro ε hε
  have hs := lower_sum univ a.contribution
    (fun i => room.val * (1 / ((2:ℝ)^120 * a.terminal i))) a.visit
  filter_upwards [hs ε hε, a.packing] with n hl hu
  rw [mass, Ratio.times_val]
  exact ((sub_le_sub_right he ε).trans hl).trans hu

def inside (n x : ℕ) : Prop :=
  Odd x ∧ 4 * (2^72095 - 1) * n ≤ 9 * 2^72095 * x ∧ 9*x < 8*n

def shell (timed : Bool) (n : ℕ) : ℝ :=
  ∑ x ∈ (Icc 1 n).filter (fun x => inside n x ∧
    (if timed then ∃ k : ℕ, k ≤ deadline n ∧ step^[k] x = 1 else reachesOne x)),
    1 / (x : ℝ)

def ShellUpper (timed : Bool) (δ : ℝ) (k : ℕ) : Prop :=
  ∃ m : ℝ, Tendsto (shell timed) atTop (𝓝 m) ∧ m ≤ δ * (width k).val

theorem shell_le (timed : Bool) (n : ℕ) : shell true n ≤ shell timed n := by
  cases timed with
  | true => exact le_rfl
  | false =>
    unfold shell
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_filter] at hx ⊢
      change x ∈ Icc 1 n ∧ inside n x ∧ (∃ k : ℕ, k ≤ deadline n ∧ step^[k] x = 1) at hx
      obtain ⟨hi, hx', k, _, hk⟩ := hx
      change x ∈ Icc 1 n ∧ inside n x ∧ reachesOne x
      exact ⟨hi,hx',k,hk⟩
    · intro x _ _
      positivity

theorem shell_transfer {timed : Bool} {δ : ℝ} {k : ℕ}
    (a : Supply (shell true)) (u : ShellUpper timed δ k) :
    mass.val ≤ δ * (width k).val := by
  obtain ⟨m, hm, hu⟩ := u
  refine le_trans ?_ hu
  by_contra! h
  let ε := (mass.val - m)/2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  have hnear : ∀ᶠ n : ℕ in atTop, shell timed n < m + ε :=
    hm.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))
  obtain ⟨n,hl,hr⟩ := ((supply_lower a ε he).and hnear).exists
  have hbad := (hl.trans (shell_le timed n)).trans_lt hr
  dsimp [ε] at hbad
  linarith only [hbad,h]

theorem centered {δ : ℝ} (hd : HasDensity δ) (a : Supply (shell true))
    (u : ShellUpper true δ 4) :
    HasDensity δ ∧ centerQuote.val < δ ∧ (1:ℝ) / 2^47237 < δ := by
  have hp := Ratio.pos (width 4) (by decide +kernel) (by decide +kernel)
  have h := lt_of_mul_lt_mul_right (center_payment.trans_le (shell_transfer a u)) hp.le
  exact ⟨hd,h,center_binary.trans h⟩

theorem ordinary {δ : ℝ} (hd : HasDensity δ) (a : Supply (shell true))
    (u : ShellUpper false δ 2) :
    HasDensity δ ∧ ordinaryQuote.val < δ ∧ (1:ℝ) / 2^47238 < δ := by
  have hp := Ratio.pos (width 2) (by decide +kernel) (by decide +kernel)
  have h := lt_of_mul_lt_mul_right (ordinary_payment.trans_le (shell_transfer a u)) hp.le
  exact ⟨hd,h,ordinary_binary.trans h⟩

end
end CollatzDeltaOne.BitwiseVisits.Projection
