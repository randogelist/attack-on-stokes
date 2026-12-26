import MasterPackage.HardyLittlewood.RoughFourth.Spine.CollisionMass
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Comparison

/-!
# Restricting the two independent starts to disjoint prime factors

There is no uniformity requirement on the threshold in X as j grows.
The retained sum uses the original normalization and the original a,b.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace MasterPackage.HardyLittlewood.RoughFourth

def separateKernel (h j X : ℕ) (a b : ℝ) (n m : ℕ) : ℝ :=
  if collides h n m then 0 else kernel4 h j X a b n m

def separateMoment (h j X : ℕ) (a b : ℝ) : ℝ :=
  ((Real.log (X:ℝ))^2 / (X:ℝ))^2 *
    ∑ n ∈ Finset.Ioc X (2*X), ∑ m ∈ Finset.Ioc X (2*X),
      separateKernel h j X a b n m

def separateCentered (h : ℕ) (S : ℝ) (j X : ℕ) : ℝ :=
  separateMoment h j X (benchA S j X) (benchB S j X) -
    benchA S j X * benchB S j X

def separateExcess (h : ℕ) (S : ℝ) (j : ℕ) : ℝ :=
  limsup (separateCentered h S j) atTop

def SeparateUpper (h : ℕ) (S : ℝ) : Prop :=
  liminf (separateExcess h S) atTop ≤ 0

theorem separate_partition (h j X : ℕ) (a b : ℝ) :
    separateMoment h j X a b + collisionMass h j X a b =
      doubleEnergy X a b (A0 h j X) (B0 h j X) := by
  unfold separateMoment collisionMass doubleEnergy
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg (fun x : ℝ => ((Real.log (X:ℝ))^2 / (X:ℝ))^2 * x)
  refine Finset.sum_congr rfl ?_
  intro n _
  unfold badStarts
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases hc : collides h n m <;> simp [separateKernel, hc, kernel4]

theorem separate_gap (h : ℕ) (S : ℝ) (j X : ℕ) :
    centered h S j X - separateCentered h S j X =
      collisionMass h j X (benchA S j X) (benchB S j X) := by
  unfold centered separateCentered
  rw [← separate_partition]
  ring

private theorem within_disjoint {h j X n : ℕ} (hh : 0 < h) (hhX : h^j ≤ X)
    (hk : Keep j X n) :
    Disjoint n.primeFactors (n+h).primeFactors := by
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  have hd : p ∣ n := (Nat.mem_primeFactors.mp h₁).2.1
  have ht : p ∣ n + h := (Nat.mem_primeFactors.mp h₂).2.1
  have hp : p ∣ h := (Nat.dvd_add_iff_right hd).mpr ht
  have hb := (Nat.pow_le_pow_left (Nat.le_of_dvd hh hp) j).trans hhX
  exact (hk.rough p h₁).not_ge hb

/-- All six intersections are empty. The disjoint unions in the last
condition encode the four intersections between different starts. -/
theorem separate_support {h j X n m : ℕ} {a b : ℝ} (hh : 0 < h) (hhX : h^j ≤ X)
    (hz : separateKernel h j X a b n m ≠ 0) :
    n ≠ m ∧ Disjoint n.primeFactors (n+h).primeFactors ∧
      Disjoint m.primeFactors (m+h).primeFactors ∧
      Disjoint (factorsAt h n) (factorsAt h m) := by
  have hd : ¬ collides h n m := fun hc => hz (by simp [separateKernel, hc])
  have hd' : Disjoint (factorsAt h n) (factorsAt h m) := by
    by_contra ht'
    exact hd ht'
  have ht : kernel4 h j X a b n m ≠ 0 := by simpa [separateKernel, hd] using hz
  have hn : A0 h j X n ≠ 0 ∨ B0 h j X n ≠ 0 := by
    by_contra! hzero
    exact ht (by simp [kernel4, hzero.1, hzero.2])
  have hm : A0 h j X m ≠ 0 ∨ B0 h j X m ≠ 0 := by
    by_contra! hzero
    exact ht (by simp [kernel4, hzero.1, hzero.2])
  have kn : Keep j X n := (hn.elim A0_support B0_support).1
  have km : Keep j X m := (hm.elim A0_support B0_support).1
  refine ⟨?_, within_disjoint hh hhX kn, within_disjoint hh hhX km, hd'⟩
  intro heq
  subst m
  have hmin : n.minFac ∈ n.primeFactors :=
    (Nat.minFac_prime kn.gt_one.ne').mem_primeFactors (Nat.minFac_dvd n)
      (by have := kn.gt_one; omega)
  have hp : n.minFac ∈ factorsAt h n := Finset.mem_union.mpr (Or.inl hmin)
  exact Finset.disjoint_left.mp hd' hp hp

private theorem upper_bounds_bdd {u : ℕ → ℝ} {a : ℝ} (h : ∀ᶠ n : ℕ in atTop, a ≤ u n) :
    BddBelow {b : ℝ | ∀ᶠ n : ℕ in atTop, u n ≤ b} := by
  refine ⟨a, ?_⟩
  intro b hb
  change ∀ᶠ n : ℕ in atTop, u n ≤ b at hb
  obtain ⟨n, hl, hu⟩ := (h.and hb).exists
  exact hl.trans hu

private theorem same_limsup {u v : ℕ → ℝ} {lo hi : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, lo ≤ u n ∧ u n ≤ hi)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 0 ≤ u n - v n ∧ u n - v n ≤ ε) :
    limsup v atTop = limsup u atTop := by
  have hw := hsmall 1 zero_lt_one
  have hv : ∀ᶠ n : ℕ in atTop, lo - 1 ≤ v n ∧ v n ≤ hi := by
    filter_upwards [hu, hw] with n hn hn'
    constructor <;> linarith only [hn.1, hn.2, hn'.1, hn'.2]
  have ul := upper_bounds_bdd (hu.mono fun _ h => h.1)
  have vl := upper_bounds_bdd (hv.mono fun _ h => h.1)
  apply le_antisymm
  · rw [Filter.limsup_eq, Filter.limsup_eq]
    refine le_csInf ⟨hi, hu.mono fun _ h => h.2⟩ ?_
    intro b hb
    change ∀ᶠ n : ℕ in atTop, u n ≤ b at hb
    apply csInf_le vl
    change ∀ᶠ n : ℕ in atTop, v n ≤ b
    filter_upwards [hb, hw] with n hn hn'
    linarith only [hn, hn'.1]
  · rw [Filter.limsup_eq (u := v)]
    refine le_csInf ⟨hi, hv.mono fun _ h => h.2⟩ ?_
    intro b hb
    change ∀ᶠ n : ℕ in atTop, v n ≤ b at hb
    by_contra! hlt
    obtain ⟨r, hr, hr'⟩ := exists_between hlt
    apply hr'.not_ge
    rw [Filter.limsup_eq]
    apply csInf_le ul
    change ∀ᶠ n : ℕ in atTop, u n ≤ r
    filter_upwards [hb, hsmall (r-b) (sub_pos.mpr hr)] with n hn hn'
    linarith only [hn, hn'.2]

variable {h : ℕ} {S : ℝ}

/-- The restriction preserves each sufficiently late inner upper limit exactly. -/
theorem AnalyticInputs.separate_eq (H : AnalyticInputs h S) :
    separateExcess h S =ᶠ[atTop] excess h S := by
  obtain ⟨⟨B, hd⟩, C, _, hc⟩ := H.comparison
  obtain ⟨M, D, _, _, hr⟩ := H
  filter_upwards [hr, hc, eventually_ge_atTop (1 : ℕ)] with j rows gap hj
  apply same_limsup (u := centered h S j) (v := separateCentered h S j)
    (lo := -(C / (j:ℝ))) (hi := B^2 + C / (j:ℝ))
  · filter_upwards [hd, gap] with X hb hx
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hs
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    constructor <;> linarith only [hs, hl, hu, sq_nonneg (pairError h S X)]
  · intro ε he
    filter_upwards [rows, collision_small h j hj he] with X r ht
    rw [separate_gap]
    exact ht _ _ r.a_pos r.b_pos

theorem AnalyticInputs.separate_limit (H : AnalyticInputs h S) :
    Tendsto (separateExcess h S) atTop (𝓝 ((deviation h S)^2)) :=
  H.limit.congr' H.separate_eq.symm

theorem AnalyticInputs.separate_iff (H : AnalyticInputs h S) :
    SeparateUpper h S ↔ UpperTest h S := by
  unfold SeparateUpper UpperTest
  rw [H.separate_limit.liminf_eq, H.limit.liminf_eq]

theorem AnalyticInputs.separate_rate (H : AnalyticInputs h S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      |separateExcess h S j - (deviation h S)^2| ≤ C / (j : ℝ) := by
  obtain ⟨C, hC, hr⟩ := H.rate
  refine ⟨C, hC, ?_⟩
  filter_upwards [hr, H.separate_eq] with j hj hq
  rw [hq]
  exact hj

end MasterPackage.HardyLittlewood.RoughFourth
