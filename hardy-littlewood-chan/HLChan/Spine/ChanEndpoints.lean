import HLChan.main

/-!
Static candidate for HLChan/Spine/ChanEndpoints.lean.
The original moment retains all k-subsets and the factor k!.
The two estimates on the approximation and overlaps are explicit
hypotheses below. Their paper proofs are in CX_CHAN_MS_B-TIER.txt.
The outstanding arithmetic estimate is WX01.
-/

set_option autoImplicit false
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood.ChanEndpoints

/-- Each h in s stands for the positive shift h+1. -/
def entries (s : Finset ℕ) (n : ℕ) : Finset ℕ :=
  s.image (fun h => n + 1 + h)

def tupleProduct (s : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ h ∈ s, (n + 1 + h)

def cut (x : ℕ) : ℕ := Nat.sqrt (2 * x)

def weight (s : Finset ℕ) (x n : ℕ) : ℝ :=
  if cut x < n then ∏ h ∈ s, Real.log ((n + 1 + h : ℕ) : ℝ) else 0

def muR (q : ℕ) : ℝ := ((ArithmeticFunction.moebius q : ℤ) : ℝ)

/-- The unpaired divisor r satisfies r ≤ z < p*r with p the least prime. -/
def crossing (z N : ℕ) : ℝ :=
  let p := N.minFac
  if p ≤ z then
    ∑ r ∈ (Finset.Icc 1 z).filter
      (fun r => r ∣ N ∧ ¬ (p ∣ r) ∧ z < p * r), muR r
  else 0

def truncated (z N : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 z).filter (fun r => r ∣ N), muR r

/-- Pair the p-free terms with their multiples by p. -/
private theorem pair_at_prime {N z p : ℕ} (hp : p.Prime) (hd : p ∣ N) :
    truncated z N =
      ∑ r ∈ (Finset.Icc 1 z).filter
        (fun r => r ∣ N ∧ ¬ (p ∣ r) ∧ z < p * r), muR r := by
  let F := (Finset.Icc 1 z).filter (fun r => r ∣ N)
  let A := F.filter (fun r => ¬ (p ∣ r))
  let B := A.filter (fun r => p * r ≤ z)
  let Y := B.image (fun r => p * r)
  have hdis : Disjoint A Y := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hr).2 (dvd_mul_right p t)
  have hsub : A ∪ Y ⊆ F := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hz⟩ := Finset.mem_filter.mp hr
      obtain ⟨hf, hnd⟩ := Finset.mem_filter.mp ha
      obtain ⟨hi, hN⟩ := Finset.mem_filter.mp hf
      have hrpos : 0 < r := (Finset.mem_Icc.mp hi).1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hrpos, hz⟩,
          (hp.coprime_iff_not_dvd.mpr hnd).mul_dvd_of_dvd_of_dvd hd hN⟩
  have hsum : (∑ q ∈ A ∪ Y, muR q) = ∑ q ∈ F, muR q := by
    refine Finset.sum_subset hsub ?_
    intro q hq hnot
    by_cases h : p ∣ q
    · obtain ⟨r, rfl⟩ := h
      obtain ⟨hi, hN⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpos, hz⟩ := Finset.mem_Icc.mp hi
      by_cases hpr : p ∣ r
      · have hns : ¬ Squarefree (p * r) := by
          intro hsf
          exact hp.prime.not_unit (hsf p (mul_dvd_mul (dvd_refl p) hpr))
        simp [muR, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
      · have hrp : 0 < r := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hpos)
        have hrz : r ≤ z := (Nat.le_mul_of_pos_left r hp.pos).trans hz
        have hrN : r ∣ N := dvd_trans (dvd_mul_left r p) hN
        have hf : r ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp, hrz⟩, hrN⟩
        have ha : r ∈ A := Finset.mem_filter.mpr ⟨hf, hpr⟩
        have hb : r ∈ B := Finset.mem_filter.mpr ⟨ha, hz⟩
        exact (hnot (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨r, hb, rfl⟩)))).elim
    · exact (hnot (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hq, h⟩)))).elim
  have him : (∑ q ∈ Y, muR q) = -(∑ r ∈ B, muR r) := by
    have hinj : Set.InjOn (fun r : ℕ => p * r) (↑B : Set ℕ) := by
      intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hp.pos hij
    unfold Y
    rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have ha : r ∈ A := (Finset.mem_filter.mp hr).1
    have hnd : ¬ p ∣ r := (Finset.mem_filter.mp ha).2
    have hcop := hp.coprime_iff_not_dvd.mpr hnd
    unfold muR
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp]
    simp
  have heq : A.filter (fun r => ¬ p * r ≤ z) =
      (Finset.Icc 1 z).filter (fun r => r ∣ N ∧ ¬ (p ∣ r) ∧ z < p * r) := by
    ext r
    simp only [A, F, Finset.mem_filter, not_le, and_assoc]
  have hsplit : (∑ r ∈ B, muR r) + (∑ r ∈ A.filter (fun r => ¬ p * r ≤ z), muR r)
      = ∑ r ∈ A, muR r :=
    Finset.sum_filter_add_sum_filter_not A (fun r => p * r ≤ z) muR
  change (∑ q ∈ F, muR q) = _
  rw [← hsum, Finset.sum_union hdis, him, ← heq, ← hsplit]
  ring

theorem crossing_identity {z N : ℕ} (hz : 1 ≤ z) (hN : 1 < N) :
    truncated z N - crossing z N = if z < N.minFac then (1 : ℝ) else 0 := by
  by_cases h : N.minFac ≤ z
  · have hp := Nat.minFac_prime (show N ≠ 1 by omega)
    rw [pair_at_prime hp (Nat.minFac_dvd N)]
    simp [crossing, h, not_lt.mpr h]
  · have heq : (Finset.Icc 1 z).filter (fun r => r ∣ N) = {1} := by
      ext r
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hr, hrz⟩, hd⟩
        by_contra hn
        exact h ((Nat.minFac_le_of_dvd (show 2 ≤ r by omega) hd).trans hrz)
      · rintro rfl
        exact ⟨⟨le_rfl, hz⟩, one_dvd _⟩
    unfold truncated
    rw [heq]
    simp [crossing, muR, h, lt_of_not_ge h, ArithmeticFunction.moebius_apply_one]

/-- The nonzero divisor terms lie above the square root of the cutoff. -/
theorem crossing_band {N z r : ℕ} (hpz : N.minFac ≤ z) (hr : 1 ≤ r) (hrz : r ≤ z)
    (hd : r ∣ N) (hn : ¬ N.minFac ∣ r) (hc : z < N.minFac * r) :
    N.minFac < r ∧ z < r * r ∧ N.minFac * r ≤ z * z := by
  have hr2 : 2 ≤ r := by
    by_contra h2
    have hr1 : r = 1 := by omega
    rw [hr1, mul_one] at hc
    omega
  have hle := Nat.minFac_le_of_dvd hr2 hd
  have hlt : N.minFac < r := lt_of_le_of_ne hle (by
    intro he
    exact hn (by simp [he]))
  exact ⟨hlt, hc.trans_le (Nat.mul_le_mul_right r hle),
    Nat.mul_le_mul (hle.trans hrz) hrz⟩

def rootCount (s : Finset ℕ) (q : ℕ) : ℕ :=
  ((Finset.range q).filter (fun a => q ∣ tupleProduct s a)).card

def smallMain (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (cut x), muR q * (rootCount s q : ℝ) / (q : ℝ)

/-- The factors at 0, 1 and composites are one. -/
def localMain (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∏ p ∈ Finset.range (cut x + 1), (ShiftPattern.mk s).toAffineSystem.singularFactor p

def totalMain (s : Finset ℕ) (x : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 x, weight s x n) * smallMain s x - (x : ℝ) * localMain s x

def row (s : Finset ℕ) (x n : ℕ) : ℝ :=
  weight s x n * crossing (cut x) (tupleProduct s n) - totalMain s x / (x : ℝ)

def residual (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, row s x n

/-- The plus sign accounts for subtraction of the crossing contribution. -/
def defect (s : Finset ℕ) (x : ℕ) : ℝ :=
  chanError ⟨s⟩ x + residual s x

def off (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, ∑ m ∈ Finset.Icc 1 x,
    if Disjoint (entries s n) (entries s m) then row s x n * row s x m else 0

def overlap (s : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 x, ∑ m ∈ Finset.Icc 1 x,
    if Disjoint (entries s n) (entries s m) then 0 else row s x n * row s x m

theorem residual_eq (s : Finset ℕ) {x : ℕ} (hx : 0 < x) :
    residual s x =
      (∑ n ∈ Finset.Icc 1 x, weight s x n * crossing (cut x) (tupleProduct s n)) -
        totalMain s x := by
  have hx' : (x : ℝ) ≠ 0 := by positivity
  have hc : (Finset.Icc 1 x).card = x := by simp [Nat.card_Icc]
  have hdiv : (x : ℝ) * (totalMain s x / (x : ℝ)) = totalMain s x := by
    field_simp
  unfold residual row
  rw [Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul, hdiv]

def roughWeight (s : Finset ℕ) (x n : ℕ) : ℝ :=
  weight s x n * (if cut x < (tupleProduct s n).minFac then (1 : ℝ) else 0)

def roughError (s : Finset ℕ) (x : ℕ) : ℝ :=
  chanError ⟨s⟩ x -
    ((∑ n ∈ Finset.Icc 1 x, roughWeight s x n) - (x : ℝ) * localMain s x)

def smallError (s : Finset ℕ) (x : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 x, weight s x n * truncated (cut x) (tupleProduct s n)) -
    (∑ n ∈ Finset.Icc 1 x, weight s x n) * smallMain s x

/-- Separate the uniform analytic bounds needed to control the defect. -/
theorem defect_eq (s : Finset ℕ) {x : ℕ} (hx : 0 < x) (hz : 1 ≤ cut x)
    (hN : ∀ n ∈ Finset.Icc 1 x, 1 < tupleProduct s n) :
    defect s x = roughError s x + smallError s x := by
  have he : (∑ n ∈ Finset.Icc 1 x, roughWeight s x n) =
      (∑ n ∈ Finset.Icc 1 x, weight s x n * truncated (cut x) (tupleProduct s n)) -
      (∑ n ∈ Finset.Icc 1 x, weight s x n * crossing (cut x) (tupleProduct s n)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n hn
    unfold roughWeight
    rw [← crossing_identity hz (hN n hn), mul_sub]
  unfold defect roughError smallError
  rw [residual_eq s hx, he]
  unfold totalMain
  ring

/-- Both orientations occur. No order restriction or factor two is needed. -/
theorem split_square (s : Finset ℕ) (x : ℕ) :
    residual s x ^ 2 = off s x + overlap s x := by
  unfold residual off overlap
  rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases h : Disjoint (entries s n) (entries s m) <;> simp [h]

def ordered (f : Finset ℕ → ℕ → ℝ) (k x B : ℕ) : ℝ :=
  (k.factorial : ℝ) * ∑ s ∈ (Finset.range B).powersetCard k, f s x

def Controlled (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ x →
      F k x B ≤ C * (x : ℝ) ^ (1 + ε) * (B : ℝ) ^ k

def squareError (s : Finset ℕ) (x : ℕ) : ℝ := chanError ⟨s⟩ x ^ 2
def squareDefect (s : Finset ℕ) (x : ℕ) : ℝ := defect s x ^ 2
def absOverlap (s : Finset ℕ) (x : ℕ) : ℝ := |overlap s x|

def ApproximationBound : Prop := Controlled (ordered squareDefect)
def OverlapBound : Prop := Controlled (ordered absOverlap)

/-- The open paper estimate. No absolute values inside this sum. -/
def WX01 : Prop := Controlled (ordered off)

theorem chan_iff_controlled : CX_CHAN_MS ↔ Controlled (ordered squareError) := by
  rfl

private theorem combine {f g a b : Finset ℕ → ℕ → ℝ}
    (h : ∀ s x, f s x ≤ 2 * (g s x + a s x + b s x))
    (hg : Controlled (ordered g)) (ha : Controlled (ordered a))
    (hb : Controlled (ordered b)) : Controlled (ordered f) := by
  intro k hk ε hε
  obtain ⟨G, hG, eG⟩ := hg k hk ε hε
  obtain ⟨A, hA, eA⟩ := ha k hk ε hε
  obtain ⟨B', hB', eB⟩ := hb k hk ε hε
  refine ⟨2 * (G + A + B'), by positivity, ?_⟩
  filter_upwards [eG, eA, eB] with x gx ax bx
  intro B hB hBx
  have hm : ordered f k x B ≤ 2 * (ordered g k x B + ordered a k x B +
      ordered b k x B) := by
    unfold ordered
    have hs : (∑ s ∈ (Finset.range B).powersetCard k, f s x) ≤
        ∑ s ∈ (Finset.range B).powersetCard k, 2 * (g s x + a s x + b s x) :=
      Finset.sum_le_sum (fun s _ => h s x)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    have hf : 0 ≤ (k.factorial : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left hs hf).trans_eq ?_
    ring
  refine hm.trans ?_
  have hsum := add_le_add (add_le_add (gx B hB hBx) (ax B hB hBx)) (bx B hB hBx)
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

theorem chan_of_disjoint (ha : ApproximationBound) (hb : OverlapBound)
    (hu : WX01) : CX_CHAN_MS := by
  apply chan_iff_controlled.mpr
  refine combine (g := off) (a := squareDefect) (b := absOverlap) ?_ hu ha hb
  intro s x
  unfold squareError squareDefect absOverlap defect
  have hs := split_square s x
  have hp := sq_nonneg (chanError ⟨s⟩ x + 2 * residual s x)
  nlinarith only [hs, hp, le_abs_self (overlap s x)]

theorem disjoint_of_chan (ha : ApproximationBound) (hb : OverlapBound)
    (hc : CX_CHAN_MS) : WX01 := by
  refine combine (g := squareError) (a := squareDefect) (b := absOverlap)
    ?_ (chan_iff_controlled.mp hc) ha hb
  intro s x
  unfold squareError squareDefect absOverlap defect
  have hs := split_square s x
  have hp := sq_nonneg (2 * chanError ⟨s⟩ x + residual s x)
  nlinarith only [hs, hp, neg_le_abs (overlap s x), abs_nonneg (overlap s x)]

theorem cx_chan_ms_iff_wx01 (ha : ApproximationBound) (hb : OverlapBound) :
    CX_CHAN_MS ↔ WX01 :=
  ⟨disjoint_of_chan ha hb, chan_of_disjoint ha hb⟩

theorem fixed_shift_of_disjoint (ha : ApproximationBound) (hb : OverlapBound)
    (hu : WX01) :
    ShiftPattern.HardyLittlewoodFixedShiftConjecture ∧ PrimeTupleAsymptotic :=
  HARDY_LITTLEWOOD_OF_CX_CHAN_MS (chan_of_disjoint ha hb hu)

end MasterPackage.HardyLittlewood.ChanEndpoints
