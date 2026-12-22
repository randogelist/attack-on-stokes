import FRONTIER10A.Spine.Receiver
import URHStage01.Spine.Arithmetic

/-! A tight fit certifies all eligible prefixes. The two samples are
compared at the common precision 2*m, with no limit or choice of zeros. -/
set_option autoImplicit false
namespace URHConditional.FRONTIER10A

open S01Core

def TightFit (c : Code) (m : ℕ) (xs : List Atom) : Prop :=
  Fit c m xs ∧ ∀ i : Fin m, |sample c m i.val - signal xs i.val| ≤ 1 / (m : ℚ)^3

/-- Checking the sharper threshold alone suffices. This avoids
evaluating every sample twice when deciding the conjunction in TightFit. -/
def PrefixTest (c : Code) (m : ℕ) (xs : List Atom) : Prop :=
  0 < m ∧ xs.length ≤ m ∧ (∀ a ∈ xs, admissible a) ∧
  ∀ i : Fin m, |sample c m i.val - signal xs i.val| ≤ 1 / (m : ℚ)^3

instance (c : Code) (m : ℕ) (xs : List Atom) : Decidable (PrefixTest c m xs) := by
  unfold PrefixTest admissible
  infer_instance

def checkTight (c : Code) (m : ℕ) (xs : List Atom) : Bool := decide (PrefixTest c m xs)

theorem checkTight_iff (c : Code) (m : ℕ) (xs : List Atom) :
    checkTight c m xs = true ↔ TightFit c m xs := by
  have he : checkTight c m xs = true ↔ PrefixTest c m xs := by simp [checkTight]
  rw [he]
  constructor
  · rintro ⟨hm,hlen,ha,herr⟩
    refine ⟨⟨hm,hlen,ha,?_⟩,herr⟩
    intro i
    exact (herr i).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rintro ⟨⟨hm,hlen,ha,_⟩,herr⟩
    exact ⟨hm,hlen,ha,herr⟩

theorem tight_margin {c : Code} {m : ℕ} {xs : List Atom} (ht : TightFit c m xs)
    (v : Fin m → ℚ) :
    9 / (11 * (m : ℚ)^2) * (∑ i : Fin m, (v i)^2) ≤ form c m v := by
  have bound := form_margin_at c m ht.1.1 (signal xs) 1 (by norm_num) ht.2 v
  rw [show (11 : ℚ) - 2 * 1 = 9 by norm_num] at bound
  exact le_trans (le_add_of_nonneg_left (energy_nonneg v xs ht.1.2.2.1)) bound

theorem prefix_error (x : Registry.Row) (hs : StageOne.Size x) {n m : ℕ}
    {xs : List Atom} (hn : x.cutoff ≤ n) (hnm : n ≤ m) (ht : TightFit x.code m xs)
    (i : Fin n) : |sample x.code n i.val - signal xs i.val| ≤ 5 / (n : ℚ)^3 := by
  obtain ⟨hn2, hd⟩ := max_le_iff.mp (show max 2 x.degree ≤ n from hn)
  have hc := StageOne.controlled_row x hs.1 hs.2
  let j : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
  have h₁ : |sample x.code n i.val - sample x.code (2*m) i.val| ≤ 2 / (n : ℚ)^3 :=
    stable_samples_twice hc n (2*m) hn2 hd (by omega) i
  have h₂ : |sample x.code m i.val - sample x.code (2*m) i.val| ≤ 2 / (m : ℚ)^3 :=
    stable_samples_twice hc m (2*m) (hn2.trans hnm) (hd.trans hnm) le_rfl j
  have h₃ : |sample x.code m i.val - signal xs i.val| ≤ 1 / (m : ℚ)^3 := ht.2 j
  have np : 0 < n := by omega
  have hn' : 0 < (n : ℚ) := by exact_mod_cast np
  have hle : (n : ℚ) ≤ (m : ℚ) := by exact_mod_cast hnm
  have hi : 1 / (m : ℚ)^3 ≤ 1 / (n : ℚ)^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn'.le hle 3)
  rw [abs_sub_comm] at h₂
  calc
    _ ≤ |sample x.code n i.val - sample x.code m i.val| +
          |sample x.code m i.val - signal xs i.val| := abs_sub_le _ _ _
    _ ≤ 2 / (n : ℚ)^3 + 2 / (m : ℚ)^3 + 1 / (m : ℚ)^3 :=
      add_le_add ((abs_sub_le _ (sample x.code (2*m) i.val) _).trans
        (add_le_add h₁ h₂)) h₃
    _ = 2 / (n : ℚ)^3 + 3 * (1 / (m : ℚ)^3) := by ring
    _ ≤ 2 / (n : ℚ)^3 + 3 * (1 / (n : ℚ)^3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num))
    _ = _ := by ring

theorem prefix_margin (x : Registry.Row) (hs : StageOne.Size x) {n m : ℕ}
    {xs : List Atom} (hn : x.cutoff ≤ n) (hnm : n ≤ m) (ht : TightFit x.code m xs)
    (v : Fin n → ℚ) :
    1 / (11 * (n : ℚ)^2) * (∑ i : Fin n, (v i)^2) ≤ form x.code n v := by
  have hn2 : 2 ≤ n := (max_le_iff.mp hn).1
  have np : 0 < n := by omega
  have bound := form_margin_at x.code n np (signal xs) 5 (by norm_num)
    (prefix_error x hs hn hnm ht) v
  rw [show (11 : ℚ) - 2 * 5 = 1 by norm_num] at bound
  exact le_trans (le_add_of_nonneg_left (energy_nonneg v xs ht.1.2.2.1)) bound

theorem pass_through (x : Registry.Row) (hs : StageOne.Size x) {n m : ℕ}
    {xs : List Atom} (hn : x.cutoff ≤ n) (hnm : n ≤ m) (ht : TightFit x.code m xs) :
    Pass x.code n := by
  have hn2 : 2 ≤ n := (max_le_iff.mp hn).1
  have np : 0 < n := by omega
  refine (pass_iff_strict _ _).mpr ⟨np, ?_⟩
  intro v hv
  have pp : (0 : ℚ) < 1 / (11 * (n : ℚ)^2) := by positivity
  exact lt_of_lt_of_le (mul_pos pp (squares_pos v hv)) (prefix_margin x hs hn hnm ht v)

theorem pass_all_of_checkTight (x : Registry.Row) (hs : StageOne.Size x)
    {m : ℕ} {xs : List Atom} (h : checkTight x.code m xs = true) :
    Pass x.code m ∧ ∀ n : ℕ, x.cutoff ≤ n → n ≤ m → Pass x.code n := by
  have ht := (checkTight_iff _ _ _).mp h
  exact ⟨pass_of_fit ht.1, fun _ hn hnm => pass_through x hs hn hnm ht⟩

/-- Only the m signed words used by the checker must agree. Neither
the two digit functions nor the tables at smaller sizes need be equal. -/
theorem prefix_of_checked_words (x : Registry.Row) (hs : StageOne.Size x)
    (c : Code) (m : ℕ) (xs : List Atom)
    (matchWords : ∀ i : Fin m, word c m i.val = word x.code m i.val)
    (h : checkTight c m xs = true) :
    Pass x.code m ∧ ∀ n : ℕ, x.cutoff ≤ n → n ≤ m → Pass x.code n := by
  apply pass_all_of_checkTight x hs (xs := xs)
  unfold checkTight at h ⊢
  apply decide_eq_true
  obtain ⟨hm,hlen,ha,he⟩ := of_decide_eq_true h
  refine ⟨hm,hlen,ha,?_⟩
  intro i
  have same : sample c m i.val = sample x.code m i.val := by
    unfold sample
    rw [matchWords i]
  rw [← same]
  exact he i

end URHConditional.FRONTIER10A
