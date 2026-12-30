import FrontierArchive.Imports

/-!
Finite restart-layer geometry.  This file is independent of the Collatz map:
its input is the arithmetic band obtained from successful square-root restarts.
All asymptotic statements use quantified natural-number inequalities.

SOURCE ONLY: not compiled in this workspace; the user's native Lean compiler
is the validation authority.
-/

namespace CollatzDagger

def lowerBand (r d : ℕ) : ℕ := r ^ (2 ^ d)

/-- Four times the sharp upper bound; this looser cutoff avoids division. -/
def upperBand (r d : ℕ) : ℕ := (4 * r) ^ (2 ^ d)

private theorem pow_mono_base_nat {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simpa only [pow_succ] using Nat.mul_le_mul ih hab

private theorem pow_mono_exp_nat {a m n : ℕ}
    (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  have hs : n = m + (n - m) := by omega
  rw [hs, pow_add]
  have hp : 0 < a ^ (n - m) := pow_pos (by omega) _
  have hpone : 1 ≤ a ^ (n - m) := by omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a ^ m) hpone

private theorem succ_le_pow_nat {a : ℕ} (ha : 2 ≤ a) (k : ℕ) :
    k + 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      have hm := Nat.mul_le_mul_left (a ^ k) ha
      nlinarith

theorem root_le_lowerBand {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    r ≤ lowerBand r d := by
  have hp : 0 < (2 : ℕ) ^ d := pow_pos (by decide) _
  have hm := pow_mono_exp_nat (a := r) (m := 1) (n := 2 ^ d) hr (by omega)
  simpa [lowerBand] using hm

theorem depth_le_lowerBand {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    d ≤ lowerBand r d := by
  have h₁ := succ_le_pow_nat (a := 2) (by decide) d
  have h₂ := succ_le_pow_nat hr (2 ^ d)
  change d ≤ r ^ (2 ^ d)
  omega

/-- A chain of `d` successful restarts has the exact lower band and the
scaled upper band.  At depth zero the upper inequality is equality. -/
theorem chain_bands (f : ℕ → ℕ) (d r : ℕ)
    (hend : f d = r)
    (hstep : ∀ i < d,
      (f (i + 1)) ^ 2 ≤ f i ∧ f i < 4 * (f (i + 1)) ^ 2) :
    lowerBand r d ≤ f 0 ∧ 4 * f 0 ≤ upperBand r d := by
  induction d generalizing f with
  | zero =>
      simpa [lowerBand, upperBand, hend]
  | succ d ih =>
      have htail : ∀ i < d,
          ((fun j => f (j + 1)) (i + 1)) ^ 2 ≤
              (fun j => f (j + 1)) i ∧
          (fun j => f (j + 1)) i <
              4 * ((fun j => f (j + 1)) (i + 1)) ^ 2 := by
        intro i hi
        exact hstep (i + 1) (by omega)
      have ht := ih (f := fun j => f (j + 1)) hend htail
      have hfirst := hstep 0 (by omega)
      have hl := pow_mono_base_nat ht.1 2
      have hu := pow_mono_base_nat ht.2 2
      constructor
      · change r ^ (2 ^ (d + 1)) ≤ f 0
        rw [pow_succ, pow_mul]
        exact hl.trans hfirst.1
      · change 4 * f 0 ≤ (4 * r) ^ (2 ^ (d + 1))
        rw [pow_succ, pow_mul]
        change (4 * f 1) ^ 2 ≤ ((4 * r) ^ (2 ^ d)) ^ 2 at hu
        nlinarith [hfirst.2]

def depthCandidates (r X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun d => lowerBand r d ≤ X)

theorem depthCandidates_nonempty {r X : ℕ} (hrX : r ≤ X) :
    (depthCandidates r X).Nonempty := by
  refine ⟨0, ?_⟩
  change 0 ∈ (Finset.range (X + 1)).filter (fun d => lowerBand r d ≤ X)
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_range.mpr (Nat.zero_lt_succ X)
  · simpa only [lowerBand, pow_zero, pow_one] using hrX

/-- Exact finite maximum of the eligible depths.  The zero value below the
first band is harmless and makes this a total natural-number definition. -/
def currentDepth (r X : ℕ) : ℕ :=
  if h : r ≤ X then
    (depthCandidates r X).max' (depthCandidates_nonempty h)
  else 0

theorem currentDepth_mem {r X : ℕ} (hrX : r ≤ X) :
    currentDepth r X ∈ depthCandidates r X := by
  simp only [currentDepth, dif_pos hrX]
  exact Finset.max'_mem _ _

theorem currentDepth_lower {r X : ℕ} (hrX : r ≤ X) :
    lowerBand r (currentDepth r X) ≤ X := by
  have hm := currentDepth_mem hrX
  exact (Finset.mem_filter.mp hm).2

theorem depth_le_currentDepth {r X d : ℕ}
    (hr : 2 ≤ r) (hrX : r ≤ X) (hband : lowerBand r d ≤ X) :
    d ≤ currentDepth r X := by
  have hdX : d ≤ X := (depth_le_lowerBand hr d).trans hband
  have hm : d ∈ depthCandidates r X := by
    simp only [depthCandidates, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hband⟩
  simp only [currentDepth, dif_pos hrX]
  exact Finset.le_max' _ _ hm

def smallCut (r X : ℕ) : ℕ :=
  upperBand r (currentDepth r X - 1)

theorem lower_depth_le_smallCut {r X n d : ℕ}
    (hr : 2 ≤ r) (hd : d < currentDepth r X)
    (hupper : n ≤ upperBand r d) :
    n ≤ smallCut r X := by
  have hdepth : d ≤ currentDepth r X - 1 := by omega
  have hexp : (2 : ℕ) ^ d ≤ 2 ^ (currentDepth r X - 1) :=
    pow_mono_exp_nat (by decide) hdepth
  have hbase : 1 ≤ 4 * r := by omega
  exact hupper.trans (pow_mono_exp_nat hbase hexp)

/-- Every source up to `X` is in the one current layer, or below the
explicit lower-layer cutoff.  Only the two band inequalities are inputs. -/
theorem current_layer_or_small {r X n d : ℕ}
    (hr : 2 ≤ r) (hrX : r ≤ X) (hnX : n ≤ X)
    (hlower : lowerBand r d ≤ n) (hupper : n ≤ upperBand r d) :
    d = currentDepth r X ∨ n ≤ smallCut r X := by
  have hd := depth_le_currentDepth hr hrX (hlower.trans hnX)
  by_cases heq : d = currentDepth r X
  · exact Or.inl heq
  · exact Or.inr (lower_depth_le_smallCut hr (by omega) hupper)

private theorem four_five_bernoulli (e : ℕ) :
    (e + 4) * 4 ^ e ≤ 4 * 5 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
      simp only [pow_succ]
      nlinarith [Nat.zero_le (e * 4 ^ e)]

private theorem geometric_ratio_bound {r e q : ℕ}
    (hr : 5 ≤ r) (he : 4 * q ≤ e) : q * 4 ^ e ≤ r ^ e := by
  have hb := four_five_bernoulli e
  have hm := Nat.mul_le_mul_right (4 ^ e) he
  have hscaled : 4 * (q * 4 ^ e) ≤ 4 * 5 ^ e := by
    calc
      4 * (q * 4 ^ e) = (4 * q) * 4 ^ e := by rw [Nat.mul_assoc]
      _ ≤ e * 4 ^ e := hm
      _ ≤ (e + 4) * 4 ^ e :=
        Nat.mul_le_mul_right (4 ^ e) (show e ≤ e + 4 by omega)
      _ ≤ 4 * 5 ^ e := hb
  have hq : q * 4 ^ e ≤ 5 ^ e := by omega
  exact hq.trans (pow_mono_base_nat hr e)

/-- Quantified sublinearity of the discarded lower layers.  The explicit
threshold is enormous but finite; no real powers or analytic limit axioms
are used. -/
theorem smallCut_sublinear {r : ℕ} (hr : 5 ≤ r) (q : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → q * smallCut r X ≤ X := by
  refine ⟨lowerBand r (4 * q + 1), ?_⟩
  intro X hX
  have hrX : r ≤ X :=
    (root_le_lowerBand (by omega : 1 ≤ r) (4 * q + 1)).trans hX
  have hK : 4 * q + 1 ≤ currentDepth r X :=
    depth_le_currentDepth (by omega) hrX hX
  have hpred : 4 * q ≤ currentDepth r X - 1 := by omega
  have hpow := succ_le_pow_nat (a := 2) (by decide) (currentDepth r X - 1)
  have he : 4 * q ≤ 2 ^ (currentDepth r X - 1) := by omega
  have hratio := geometric_ratio_bound hr he
  have hmul := Nat.mul_le_mul_right
    (r ^ (2 ^ (currentDepth r X - 1))) hratio
  have hsplit : currentDepth r X = (currentDepth r X - 1) + 1 := by omega
  have hdouble : 2 ^ currentDepth r X =
      2 ^ (currentDepth r X - 1) * 2 := by
    conv_lhs => rw [hsplit]
    rw [pow_succ]
  have hsmall : q * smallCut r X ≤ lowerBand r (currentDepth r X) := by
    unfold smallCut upperBand lowerBand
    rw [hdouble, pow_mul]
    simpa only [mul_pow, pow_two, Nat.mul_assoc] using hmul
  exact hsmall.trans (currentDepth_lower hrX)

end CollatzDagger
