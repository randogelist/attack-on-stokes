import CollatzDeltaOne.main

/-!
Two uses of the same lower profile. The marked estimate concerns a fixed
layer. The unmarked estimate is needed only for a finite set of sites.
In particular, no comparison of two different lifts in a cell is assumed.
-/
namespace CollatzDeltaOne.ShortCut.Profile
open Filter Finset Topology CollatzAP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

def MarkedBound : Prop :=
  ∀ i : Fin cells, 2 * weight ≤ (cells : ℝ) * rowMass i

theorem row_of_marked (h : MarkedBound) : RowBound := by
  intro i
  have hn : (0 : ℝ) ≤ cells := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left (h i) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)
  have he := mul_nonneg hn weight_pos.le
  linarith only [hm, he, weight_pos]

theorem row_has_member (h : MarkedBound) (i : Fin cells) : (row i).Nonempty := by
  by_contra hn
  have he : row i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have hz : rowMass i = 0 := by unfold rowMass; rw [he, sum_empty]
  have hp := h i
  rw [hz, mul_zero] at hp
  exact (not_le_of_gt (mul_pos (by norm_num : (0:ℝ) < 2) weight_pos)) hp

/-- Uniform input laws may choose different representatives independently. -/
def MeanProfile (m : ℕ → ℝ) : Prop :=
  ∀ y : Fin cells → ℕ, (∀ i, y i ∈ row i) →
    (43/100 : ℝ) * cells ≤ ∑ i, m (y i)

def LowerProfile (m : ℕ → ℝ) : Prop :=
  ∀ n ∈ Inverse.layer depth, 0 ≤ m n ∧
    ∀ᶠ k : ℕ in atTop, m n ≤ Inverse.atNode (2*k) n + 1/10000

private theorem self_comparison {v : ℝ} (hv : 0 ≤ v) :
    Reserve.Comparison v v 0 := by
  refine ⟨hv, le_rfl, ?_, ?_⟩
  · rw [sub_self, Real.sqrt_zero, mul_zero, zero_add]
    norm_num
  · have hh : 0 ≤ Reserve.coarse (Reserve.x₀ - 11/50) := by
      unfold Reserve.coarse
      positivity
    linarith only [hh, hv]

theorem rank_of_profile (hn : ∀ i : Fin cells, (row i).Nonempty)
    {m : ℕ → ℝ} (hm : MeanProfile m) (hl : LowerProfile m) : RankComparison := by
  classical
  have hex (i : Fin cells) : ∃ y ∈ row i, ∀ n ∈ row i, m y ≤ m n :=
    Finset.exists_min_image (row i) m (hn i)
  choose y hy hmin using hex
  let g : Fin cells → ℝ := fun i => m (y i)
  refine ⟨g, fun n => g (label n), fun _ => 0, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (91:ℝ)/1000 ≤ 43/100)
      (Nat.cast_nonneg cells)).trans (hm y hy)
  · intro n _
    have hmem : y (label n) ∈ Inverse.layer depth :=
      (Finset.mem_filter.mp (hy (label n))).1
    exact self_comparison (hl _ hmem).1
  · intro n hn'
    have hrow : n ∈ row (label n) := Finset.mem_filter.mpr ⟨hn', rfl⟩
    exact (hl n hn').2.mono fun _ hk => (hmin (label n) n hrow).trans hk

theorem original_of_profile (hr : MarkedBound) {m : ℕ → ℝ}
    (hm : MeanProfile m) (hl : LowerProfile m) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  CollatzDeltaOne.main (row_of_marked hr) (rank_of_profile (row_has_member hr) hm hl)

/-- The subfamily in row i passing through the fixed site y after t
forward steps. Only the segment before reaching y is charged here. -/
def terminal (i : Fin cells) (t y : ℕ) : ℝ :=
  ∑ n ∈ (row i).filter (fun n => orbit t n = y), Inverse.factor t n

private theorem factor_floor (d n : ℕ) :
    (1:ℝ) / 2^d ≤ Inverse.factor d n :=
  div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)) (by positivity)

theorem terminal_le {d t : ℕ} (ht : d+t = depth) (i : Fin cells) (y : ℕ) :
    ((1:ℝ) / 2^d) * terminal i t y ≤ rowMass i := by
  unfold terminal rowMass
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun n => orbit t n = y) (row i))
    (fun n _ _ => Inverse.factor_nonneg depth n))
  refine sum_le_sum ?_
  intro n hn
  have he : orbit t n = y := (mem_filter.mp hn).2
  have hf : Inverse.factor depth n = Inverse.factor d y * Inverse.factor t n := by
    calc
      Inverse.factor depth n = Inverse.factor (d+t) n :=
        congrArg (fun s => Inverse.factor s n) ht.symm
      _ = _ := by rw [Inverse.factor_cut, he]
  rw [hf]
  exact mul_le_mul_of_nonneg_right (factor_floor _ _) (Inverse.factor_nonneg _ _)

def spread (d : ℕ) : ℝ := ((1:ℝ) / 2^d) * (2/5)

def TerminalEstimate (t : ℕ) : Prop :=
  ∀ i : Fin cells, ∃ y : ℕ, (2:ℝ)/5 ≤ (cells:ℝ) * terminal i t y

theorem marked_of_terminal {d t : ℕ} (ht : d+t = depth)
    (hs : 2 * weight ≤ spread d) (he : TerminalEstimate t) : MarkedBound := by
  intro i
  obtain ⟨y,hy⟩ := he i
  refine hs.trans ?_
  calc
    spread d ≤ ((1:ℝ)/2^d) * ((cells:ℝ) * terminal i t y) :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    _ = (cells:ℝ) * (((1:ℝ)/2^d) * terminal i t y) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (terminal_le ht i y) (Nat.cast_nonneg _)

theorem via_original {d t : ℕ} (ht : d+t = depth) (hs : 2 * weight ≤ spread d)
    (he : TerminalEstimate t) {m : ℕ → ℝ} (hm : MeanProfile m) (hl : LowerProfile m) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  original_of_profile (marked_of_terminal ht hs he) hm hl

private theorem lin_pow (l : ℕ) (hl : 1 ≤ l) :
    2 * (l : ℝ) ≤ (2:ℝ)^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : l = 0
    · subst l
      norm_num
    have hu := ih (by omega)
    have ht : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    rw [pow_succ, Nat.cast_succ]
    linarith

private theorem enough_depth (q l d : ℕ) (hl : 1 ≤ l) (hd : d+3 ≤ q*l) :
    2 * ((2*(l:ℝ))^q / 4^(q*l)) ≤ spread d := by
  have hn : (2*(l:ℝ))^q ≤ (2:ℝ)^(q*l) := by
    rw [Nat.mul_comm q l, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (lin_pow l hl) q
  have he : (2:ℝ)^(q*l) * 2^(q*l) = 4^(q*l) := by
    rw [← mul_pow]
    norm_num
  have hs : (5:ℝ) * 2^d ≤ 2^(q*l) := by
    calc
      _ ≤ (2:ℝ)^d * 2^3 := by
        rw [mul_comm (5:ℝ)]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2:ℝ)^(d+3) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  have hc := (mul_le_mul hn hs (by positivity) (by positivity)).trans_eq he
  unfold spread
  rw [← mul_div_assoc, show (1:ℝ)/2^d * (2/5) = (2/5)/2^d by ring, div_le_div_iff₀
    (by positivity : 0 < (4:ℝ)^(q*l)) (by positivity : 0 < (2:ℝ)^d)]
  linarith only [hc]

def earlyDepth := 2 * ((2^28 : ℕ) * L)

private theorem depth_gap (s q l : ℕ) (hl : 1 ≤ l) (hq : 2*s+3 ≤ q) :
    2*(s*l)+3 ≤ q*l := by
  have hm := Nat.mul_le_mul_right l hq
  rw [Nat.add_mul] at hm
  rw [← Nat.mul_assoc]
  omega

theorem early_reserve : 2 * weight ≤ spread earlyDepth :=
  enough_depth Q L earlyDepth (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3:ℕ)) (2^34 : ℕ)))
    (depth_gap (2^28) Q L
      (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3:ℕ)) (2^34 : ℕ)))
      (by unfold Q; norm_num))

private theorem total_eq (s q l : ℕ) (h : s ≤ q) :
    2*(s*l) + 2*((q-s)*l) = 2*(q*l) := by
  rw [← Nat.mul_add, ← Nat.add_mul, Nat.add_sub_of_le h]

def remaining := 2 * ((Q - 2^28) * L)

theorem marked_target (he : TerminalEstimate remaining) {m : ℕ → ℝ}
    (hm : MeanProfile m) (hl : LowerProfile m) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  via_original (total_eq (2^28) Q L (by unfold Q; norm_num)) early_reserve he hm hl

/-- An attaining site may depend on the time. -/
theorem frequent_of_average {ι : Type} [Fintype ι] [Nonempty ι]
    {d : ℕ} (y : ι → ℕ) (hy : ∀ i, y i ∈ Inverse.layer d)
    (h : ∃ᶠ t : ℕ in atTop,
      (2/5 : ℝ) * Fintype.card ι ≤ ∑ i, Inverse.atNode t (y i)) :
    ∃ᶠ t : ℕ in atTop, spread d ≤ Inverse.weight t := by
  classical
  refine frequently_atTop.2 ?_
  intro N
  obtain ⟨t,ht,ht'⟩ := frequently_atTop.1 h N
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun z => Inverse.atNode t (y z)) Finset.univ_nonempty
  have hi : (2:ℝ)/5 ≤ Inverse.atNode t (y i) := by
    have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_right _ hc
    refine ht'.trans ?_
    calc
      _ ≤ ∑ _z : ι, Inverse.atNode t (y i) := sum_le_sum (fun z hz => hmax z hz)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  refine ⟨d+t, ht.trans (Nat.le_add_left _ _), ?_⟩
  have hnn (z : ℕ) : 0 ≤ Inverse.atNode t z := by
    unfold Inverse.atNode
    exact sum_nonneg fun n _ => Inverse.factor_nonneg t n
  rw [Inverse.cut]
  calc
    spread d ≤ Inverse.factor d (y i) * Inverse.atNode t (y i) :=
      mul_le_mul (factor_floor _ _) hi (by norm_num) (Inverse.factor_nonneg _ _)
    _ ≤ _ := single_le_sum (f := fun z => Inverse.factor d z * Inverse.atNode t z)
      (fun z _ => mul_nonneg (Inverse.factor_nonneg _ _) (hnn z)) (hy i)

theorem from_average {ι : Type} [Fintype ι] [Nonempty ι]
    {d : ℕ} (y : ι → ℕ) (hy : ∀ i, y i ∈ Inverse.layer d)
    (h : ∃ᶠ t : ℕ in atTop,
      (2/5 : ℝ) * Fintype.card ι ≤ ∑ i, Inverse.atNode t (y i)) :
    ∃ δ : ℝ, 1 / (10 * drift * 2^d) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨A,ha,_,hu,ht⟩ := density_limit
  have hw : spread d ≤ 4*A := by
    apply Inverse.lower_of_frequent ha
    intro ε he
    exact (frequent_of_average y hy h).mono (fun _ hw => (sub_le_self _ he.le).trans hw)
  refine ⟨A / drift, ?_, hu, ht⟩
  have hp := drift_pos
  calc
    (1:ℝ) / (10 * drift * 2^d) = spread d / (4*drift) := by
      unfold spread
      field_simp
      <;> ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hp) hp]
      exact (mul_le_mul_of_nonneg_right hw hp.le).trans_eq (by ring)

theorem direct_target {ι : Type} [Fintype ι] [Nonempty ι]
    (y : ι → ℕ) (hy : ∀ i, y i ∈ Inverse.layer earlyDepth)
    (h : ∃ᶠ t : ℕ in atTop,
      (2/5 : ℝ) * Fintype.card ι ≤ ∑ i, Inverse.atNode t (y i)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  have hk : kappa ≤ spread earlyDepth :=
    (mul_le_mul_of_nonneg_right (by norm_num : (99:ℝ)/1000 ≤ 2) weight_pos.le).trans early_reserve
  apply CollatzDeltaOne.of_cofinal_weight
  intro ε he
  exact (frequent_of_average y hy h).mono (fun _ hw =>
    (sub_le_self _ he.le).trans (hk.trans hw))

end
end CollatzDeltaOne.ShortCut.Profile
