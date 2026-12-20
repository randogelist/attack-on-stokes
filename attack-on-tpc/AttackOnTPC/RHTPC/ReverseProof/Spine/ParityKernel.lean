import AttackOnTPC.RHTPC.Spine.MellinRates
import AttackOnTPC.RHTPC.Spine.LogWeight

/-!
# An integer-sampled parity integral for twin starts

Use the logarithmic average at the even endpoints Y = 2 X. The parity
kernel for p is exactly the integral over [X, 2 X] of the indicator of
odd floor(x / p), with measure dx / x. Each summand is one unit cell.
Shifting a cell by p flips the parity. This gives a uniform lower bound
without a limiting argument for the kernel or an estimate for twin gaps.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def parityBit (p n : ℕ) : ℝ := if (n / p) % 2 = 1 then 1 else 0

def logCell (n : ℕ) : ℝ := Real.log (n+1 : ℕ) - Real.log n

def parityCell (p n : ℕ) : ℝ := parityBit p n * logCell n

def parityKernel (p X : ℕ) : ℝ := ∑ n ∈ Finset.Ico X (2*X), parityCell p n

private theorem parityCell_nonneg (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ parityCell p n := by
  have hw : 0 ≤ logCell n := le_trans (by positivity) (logWeight_step hn).1
  unfold parityCell parityBit
  split <;> simp [hw]

theorem parityKernel_bounds (p : ℕ) {X : ℕ} (hx : 1 ≤ X) :
    0 ≤ parityKernel p X ∧ parityKernel p X ≤ 1 := by
  unfold parityKernel
  constructor
  · exact Finset.sum_nonneg fun n hn =>
      parityCell_nonneg p (hx.trans (Finset.mem_Ico.mp hn).1)
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  calc
    _ ≤ ∑ _n ∈ Finset.Ico X (2*X), (X : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := (Finset.mem_Ico.mp hn).1
      have hw : logCell n ≤ (X : ℝ)⁻¹ :=
        (logWeight_step (hx.trans hn')).2.trans (inv_anti₀ hx' (Nat.cast_le.mpr hn'))
      unfold parityCell parityBit
      split
      · simpa only [one_mul] using hw
      · rw [zero_mul]
        positivity
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*X-X=X by omega,
        mul_inv_cancel₀ hx'.ne']

private theorem parity_flip_bound {p X n : ℕ} (hp : 0 < p) (hx : 1 ≤ X)
    (hn : X ≤ n) (hn' : n + p < 2*X) :
    (2 * (X : ℝ))⁻¹ ≤ parityCell p n + parityCell p (n+p) := by
  have hw : ∀ i : ℕ, X ≤ i → i < 2*X → (2 * (X : ℝ))⁻¹ ≤ logCell i := by
    intro i hi hi'
    refine le_trans ?_ (logWeight_step (hx.trans hi)).1
    exact inv_anti₀ (by positivity) (by exact_mod_cast (show i + 1 ≤ 2 * X by omega))
  have h1 := hw n hn (by omega)
  have h2 := hw (n+p) (by omega) hn'
  unfold parityCell parityBit
  rw [Nat.add_div_right n hp]
  by_cases he : n / p % 2 = 1
  · have hne : (n / p + 1) % 2 ≠ 1 := by omega
    simpa only [if_pos he, if_neg hne, one_mul, zero_mul, add_zero] using h1
  · have he' : (n / p + 1) % 2 = 1 := by omega
    simpa only [if_neg he, if_pos he', zero_mul, one_mul, zero_add] using h2

theorem parityKernel_lower {p X : ℕ} (hp : 0 < p) (hx : 2*p ≤ X) :
    1/8 ≤ parityKernel p X := by
  have hx1 : 1 ≤ X := by omega
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx1
  let s := Finset.Ico X (2*X-p)
  let f := fun n : ℕ => n + p
  have hsub : s ⊆ Finset.Ico X (2*X) := by
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr ⟨hl,by omega⟩
  have him : s.image f ⊆ Finset.Ico X (2*X) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn
    unfold f
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hsum : ∀ u : Finset ℕ, u ⊆ Finset.Ico X (2*X) →
      ∑ n ∈ u, parityCell p n ≤ parityKernel p X := by
    intro u hu
    exact Finset.sum_le_sum_of_subset_of_nonneg hu (fun n hn _ =>
      parityCell_nonneg p (hx1.trans (Finset.mem_Ico.mp hn).1))
  have hshift := hsum _ him
  rw [Finset.sum_image (show Set.InjOn f (↑s : Set ℕ) from
    fun _ _ _ _ he => Nat.add_right_cancel he)] at hshift
  have hl : 1 / 4 ≤ (∑ _n ∈ s, (2 * (X : ℝ))⁻¹) := by
    have hc : X ≤ 2*s.card := by
      unfold s
      rw [Nat.card_Ico]
      omega
    have hc' : (X:ℝ) ≤ 2 * (s.card : ℝ) := by exact_mod_cast hc
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < 2 * (X:ℝ))]
    linarith only [hc']
  have hu : (∑ _n ∈ s, (2 * (X : ℝ))⁻¹) ≤ parityKernel p X + parityKernel p X := by
    refine le_trans ?_ (add_le_add (hsum _ hsub) hshift)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hn
    exact parity_flip_bound hp hx1 ha (by omega)
  linarith only [hl,hu]

def parityStarts (X : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2*X)).filter (fun p => p.Prime ∧ (p+2).Prime)

def parityMass (X : ℕ) : ℝ :=
  ∑ p ∈ parityStarts X, Real.log p * parityKernel p X

/-- Bounded error form of the dyadic parity expansion, sampled at Y = 2 X. -/
def ParityExpansion (E : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, ∀ᶠ X : ℕ in atTop, |E X - parityMass X| ≤ D

private theorem parity_mass_lower {p X : ℕ} (ht : TwinAt p) (hx : 2*p ≤ X) :
    Real.log p * (1/8) ≤ parityMass X := by
  have hp := ht.1.two_le
  have hx1 : 1 ≤ X := by omega
  have hm : p ∈ parityStarts X :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,by omega⟩,ht⟩
  have hp1 : 1 ≤ p := by omega
  refine le_trans (mul_le_mul_of_nonneg_left (parityKernel_lower ht.1.pos hx)
    (Real.log_nonneg (by exact_mod_cast hp1 : (1:ℝ) ≤ p))) ?_
  unfold parityMass
  refine Finset.single_le_sum (f := fun q : ℕ => Real.log q * parityKernel q X) ?_ hm
  intro q hq
  have hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 2)
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hq1)) (parityKernel_bounds q hx1).1

theorem parity_tendsto_iff_tpc {E : ℕ → ℝ} (h : ParityExpansion E) :
    Tendsto E atTop atTop ↔ AttackOnTPC.TwinPrimeConjecture := by
  obtain ⟨D,hD⟩ := h
  constructor
  · intro hE N
    let C := ∑ n ∈ Finset.Icc 2 N, Real.log n
    obtain ⟨X,hX,herr,hbig⟩ := ((eventually_ge_atTop (1:ℕ)).and
      (hD.and (hE.eventually (eventually_gt_atTop (C+D))))).exists
    by_contra hn
    have hsub : parityStarts X ⊆ Finset.Icc 2 N := by
      intro p hp
      obtain ⟨hr,ht⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
        le_of_not_gt (fun hlt => hn ⟨p,hlt.le,ht⟩)⟩
    have hlog : ∀ p : ℕ, p ∈ Finset.Icc 2 N → 0 ≤ Real.log p := by
      intro p hp
      have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hp).1
      exact Real.log_nonneg (by exact_mod_cast hp1)
    have hmass : parityMass X ≤ C := by
      calc
        _ ≤ ∑ p ∈ parityStarts X, Real.log p :=
          Finset.sum_le_sum fun p hp =>
            mul_le_of_le_one_right (hlog p (hsub hp)) (parityKernel_bounds p hX).2
        _ ≤ C := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn' _ => hlog n hn')
    change C + D < E X at hbig
    linarith only [hmass,hbig,(abs_le.mp herr).2]
  · intro ht
    refine tendsto_atTop.2 fun A => ?_
    obtain ⟨M,hM⟩ := eventually_atTop.1
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (8 * (A+D))))
    obtain ⟨p,hp,htp⟩ := ht M
    have hlarge : 8 * (A+D) ≤ Real.log p := hM p hp
    filter_upwards [hD, eventually_ge_atTop (2*p)] with X herr hx
    linarith only [hlarge,parity_mass_lower htp hx,(abs_le.mp herr).1]

theorem parityMass_iff_tpc :
    Tendsto parityMass atTop atTop ↔ AttackOnTPC.TwinPrimeConjecture := by
  apply parity_tendsto_iff_tpc
  exact ⟨0, Filter.Eventually.of_forall fun X => by simp⟩

/-- For q(n) = log Q(n), the logarithmic average at Y = 2 X.
The n = 0 term has zero weight, so Q need only be specified on positive integers. -/
def evenLogAverage (q : ℕ → ℝ) (X : ℕ) : ℝ :=
  (2*(X:ℝ)) * Real.log 2 - (1/2) * Real.log (2 * Real.pi) * Real.log (2*(X:ℝ)) -
    ∑ n ∈ Finset.range (2*X), q n * logCell n

/-- Finite parity identity for logarithms f(n) = log F(n), q(n) = log Q(n).
The cutoff may exceed n because for p > n both bits vanish. -/
def LogParityIdentity (f q : ℕ → ℝ) : Prop :=
  ∀ X n : ℕ, 1 ≤ n → n < 2*X →
    f n - q n = ∑ p ∈ parityStarts X, Real.log p * (parityBit p n - parityBit (2*p) n)

/-- Bounded average for the factorial reference function alone. -/
def StirlingBaseline (f : ℕ → ℝ) : Prop :=
  ∃ D : ℝ, ∀ᶠ X : ℕ in atTop, |evenLogAverage f X| ≤ D

private theorem parityCell_pair (p n : ℕ) :
    parityCell (2*p) (2*n) + parityCell (2*p) (2*n+1) = parityCell p n := by
  have he : parityBit (2*p) (2*n) = parityBit p n := by
    unfold parityBit
    rw [← Nat.div_div_eq_div_mul, show 2*n/2 = n by omega]
  have ho : parityBit (2*p) (2*n+1) = parityBit p n := by
    unfold parityBit
    rw [← Nat.div_div_eq_div_mul, show (2*n+1)/2 = n by omega]
  unfold parityCell
  rw [he,ho,← mul_add]
  by_cases hn : n = 0
  · simp [hn,parityBit]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h2 : (2:ℝ) ≠ 0 := by norm_num
  have hs : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  congr 1
  unfold logCell
  rw [show 2*n+1+1 = 2*(n+1) by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul h2 hs, Real.log_mul h2 hn']
  ring

private theorem parity_half_sum (p X : ℕ) :
    (∑ n ∈ Finset.range (2*X), parityCell (2*p) n) =
      ∑ n ∈ Finset.range X, parityCell p n := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [show 2 * (X+1) = 2*X+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc, parityCell_pair, Finset.sum_range_succ]

theorem parity_dyadic_sum (p X : ℕ) :
    (∑ n ∈ Finset.range (2*X),
      (parityBit p n - parityBit (2*p) n) * logCell n) = parityKernel p X := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  change (∑ n ∈ Finset.range (2*X), parityCell p n) -
    (∑ n ∈ Finset.range (2*X), parityCell (2*p) n) = parityKernel p X
  rw [parity_half_sum]
  have hu : Finset.range (2*X) = Finset.range X ∪ Finset.Ico X (2*X) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hd : Disjoint (Finset.range X) (Finset.Ico X (2*X)) := by
    rw [Finset.disjoint_left]
    exact fun i hi hi' => (Finset.mem_range.mp hi).not_ge (Finset.mem_Ico.mp hi').1
  unfold parityKernel
  rw [hu, Finset.sum_union hd, add_sub_cancel_left]

theorem parity_log_difference {f q : ℕ → ℝ} (hid : LogParityIdentity f q) (X : ℕ) :
    evenLogAverage q X - evenLogAverage f X = parityMass X := by
  unfold evenLogAverage
  have hsub (x y z : ℝ) : x - y - (x - z) = z - y := by ring
  rw [hsub, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ n ∈ Finset.range (2*X), ∑ p ∈ parityStarts X,
        Real.log p * ((parityBit p n - parityBit (2*p) n) * logCell n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases h0 : n = 0
      · simp [h0, logCell]
      rw [← sub_mul,hid X n (by omega) (Finset.mem_range.mp hn),Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = parityMass X := by
      rw [Finset.sum_comm]
      unfold parityMass
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, parity_dyadic_sum]

/-- Taking the exact difference bypasses the Stirling estimate entirely. -/
theorem logRatioAverage_iff_tpc {f q : ℕ → ℝ} (hid : LogParityIdentity f q) :
    Tendsto (fun X => evenLogAverage q X - evenLogAverage f X) atTop atTop ↔
      AttackOnTPC.TwinPrimeConjecture := by
  have he : (fun X => evenLogAverage q X - evenLogAverage f X) = parityMass :=
    funext (parity_log_difference hid)
  rw [he]
  exact parityMass_iff_tpc

theorem parityExpansion_of_log {f q : ℕ → ℝ} (hid : LogParityIdentity f q)
    (hb : StirlingBaseline f) : ParityExpansion (evenLogAverage q) := by
  obtain ⟨D,hD⟩ := hb
  refine ⟨D,?_⟩
  filter_upwards [hD] with X hx
  rw [← parity_log_difference hid X, sub_sub_cancel]
  exact hx

theorem evenLogAverage_iff_tpc {f q : ℕ → ℝ} (hid : LogParityIdentity f q)
    (hb : StirlingBaseline f) :
    Tendsto (evenLogAverage q) atTop atTop ↔ AttackOnTPC.TwinPrimeConjecture :=
  parity_tendsto_iff_tpc (parityExpansion_of_log hid hb)

end AttackOnTPC.RHTPC
