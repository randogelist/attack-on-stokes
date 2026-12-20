import FRONTIER_PRIME.Spine.Sieve
import FRONTIER_PRIME.Spine.Scales

/-!
The finite tests and universes are fixed here. For a small trial variable
we disable a test at d ≥ t other than 1. This keeps prime t = d in the count.
Changing the usual divisor tests affects at most max(d,e) terms per pair.
-/
noncomputable section
namespace FrontierPrime

def trial (P : ℕ → ℕ) (d t : ℕ) : ℝ :=
  if d = 1 ∨ (d < t ∧ d ∣ P t) then 1 else 0

def forms (a b t : ℕ) : ℕ := t * (a*t+1) * (b*(a*t+1)+1)

def trialRange (X a b : ℕ) : Finset ℕ := Finset.Icc 3 ((2*X)/(a*b))

def splitRange (X m : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2*X)).filter fun t =>
    Nat.Prime (m*t+1) ∧ m*t+1 ∣ mersenne t

def pairMoment (Ω : Finset ℕ) (P : ℕ → ℕ) (d e : ℕ) : ℝ :=
  ∑ t ∈ Ω, trial P d t * trial P e t

/-- Only indices at most the twentieth root of X are allowed. -/
structure Plan (X : ℕ) where
  D : Finset ℕ
  w : ℕ → ℝ
  one : 1 ∈ D
  normalize : w 1 = 1
  level : ℕ
  size : level ^ 20 ≤ X
  support : ∀ d ∈ D, 1 ≤ d ∧ d ≤ level
  coeff : ∀ d ∈ D, |w d| ≤ (d : ℝ)

theorem Plan.survive {X : ℕ} (p : Plan X) (P : ℕ → ℕ) (t : ℕ)
    (h : ∀ d : ℕ, 1 < d → d < t → ¬ d ∣ P t) :
    sieveWeight p.D p.w (trial P) t = 1 := by
  unfold sieveWeight
  rw [Finset.sum_eq_single_of_mem 1 p.one]
  · simp [trial, p.normalize]
  · intro d hd hne
    have hpos := (p.support d hd).1
    have hz : ¬ (d = 1 ∨ (d < t ∧ d ∣ P t)) := by
      rintro (he | ⟨hl,hdv⟩)
      · exact hne he
      · exact h d (by omega) hl hdv
    rw [trial, if_neg hz, mul_zero]

private theorem prime_factor_ge {l u : ℕ} (hl : Nat.Prime l)
    (hu : Nat.Prime u) (hd : l ∣ u) : u ≤ l := by
  rcases (Nat.dvd_prime hu).mp hd with he | he
  · exact (hl.ne_one he).elim
  · exact he.ge

theorem triple_survives {X a b t : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p : Plan X) (ht : t ∈ tripleSet X a b) :
    sieveWeight p.D p.w (trial (forms a b)) t = 1 := by
  obtain ⟨_, hp, hq, hr⟩ := Finset.mem_filter.mp ht
  have htq : t ≤ a*t+1 := by
    have h : 1*t ≤ a*t := Nat.mul_le_mul_right _ (by omega)
    rw [one_mul] at h
    omega
  have hqr : a*t+1 ≤ b*(a*t+1)+1 := by
    have h : 1*(a*t+1) ≤ b*(a*t+1) := Nat.mul_le_mul_right _ (by omega)
    rw [one_mul] at h
    omega
  apply p.survive
  intro d hd hlt hdiv
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hl' : l < t := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hld) hlt
  have hz : l ∣ t * (a*t+1) * (b*(a*t+1)+1) := dvd_trans hld hdiv
  rcases hl.dvd_mul.mp hz with h | h
  · rcases hl.dvd_mul.mp h with h | h
    · exact (not_le_of_gt hl') (prime_factor_ge hl hp h)
    · exact (not_le_of_gt hl') (htq.trans (prime_factor_ge hl hq h))
  · exact (not_le_of_gt hl') (htq.trans (hqr.trans (prime_factor_ge hl hr h)))

theorem split_survives {X m t : ℕ} (p : Plan X) (ht : t ∈ splitRow X m) :
    sieveWeight p.D p.w (trial id) t = 1 := by
  have hp := (mem_splitRow.mp ht).2.1
  apply p.survive
  intro d hd hlt hdiv
  change d ∣ t at hdiv
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

theorem split_subset (X m : ℕ) : splitRow X m ⊆ splitRange X m := by
  intro t ht
  obtain ⟨hI, _, hq, hd⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨hI, hq, hd⟩

theorem triple_subset (X a b : ℕ) : tripleSet X a b ⊆ trialRange X a b :=
  fun _ ht => (Finset.mem_filter.mp ht).1

/-- Actual second moments. Densities belong to the arithmetic input. -/
def residual (Ω : Finset ℕ) (P : ℕ → ℕ) (Y : ℝ)
    (g : ℕ → ℕ → ℝ) (d e : ℕ) : ℝ := pairMoment Ω P d e - Y * g d e

/-- A finite certificate obtained from the two separate quadratic estimates. -/
theorem Plan.upper {X : ℕ} (p : Plan X) {T Ω : Finset ℕ} {P : ℕ → ℕ}
    (hsub : T ⊆ Ω) (hs : ∀ t ∈ T, sieveWeight p.D p.w (trial P) t = 1)
    {Y B : ℝ} {g : ℕ → ℕ → ℝ} (hY : 0 ≤ Y)
    (hm : Y * sieveForm p.D p.w g ≤ B)
    (he : sieveError p.D p.w (residual Ω P Y g) ≤ B) :
    (T.card : ℝ) ≤ 2 * B := by
  let c : SieveCertificate T (2*B) :=
    { Ω := Ω
      D := p.D
      A := trial P
      w := p.w
      Y := Y
      g := g
      err := residual Ω P Y g
      main := sieveForm p.D p.w g
      remainder := B
      subset := hsub
      unit_on_hits := hs
      pair_moment := by
        intro d _ e _
        unfold residual pairMoment
        ring
      Y_nonneg := hY
      main_le := le_rfl
      error_le := (abs_sieveForm_le_sieveError _ _ _).trans he
      total_le := by linarith }
  exact c.card_le

end FrontierPrime
end
