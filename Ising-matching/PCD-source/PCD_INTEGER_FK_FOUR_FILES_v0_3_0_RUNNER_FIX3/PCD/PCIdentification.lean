import PCD.PCTheo

/-!
# 4. Identification proof and explicit uninstantiated FK inputs

This file proves a genuine implication for the actual configurations defined
in PCInf. It neither assumes pc_inf = pc_theo nor uses the calibrated predictor.

FiniteFKFacts records finite FK monotonicity/root facts. FKSharpnessFacts records
interiority and a subcritical inverse-square decay estimate. These structures
have NO globally constructed inhabitant in this package. Passing an audit of
logical dependencies would not remove the theorem's explicit parameters.

The inverse-square estimate is weaker than subcritical exponential decay in
Duminil-Copin--Raoufi--Tassion (Annals, 2019, Theorem 1.2). The analytic paper
proof justifies that input; this source does not formalize that paper.
-/

namespace PCD.IntegerFK
noncomputable section

/-- Finite FK facts to be proved for the actual wired lattice definitions. -/
structure FiniteFKFacts (d q : ℕ) : Prop where
  strictMono : ∀ R : ℕ, 1 ≤ R →
    StrictMonoOn (W d q R) (Set.Icc (0 : ℝ) 1)
  rootExists : ∀ R m : ℕ, 2 ≤ R → 2 ≤ m →
    ∃ r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ W d q R r = (1 : ℝ) / m
  full : ∀ n : ℕ, W d q (n + 1) 1 = 1

/-- Physical analytical input, not an empirical calibration. -/
structure FKSharpnessFacts (d q : ℕ) : Prop where
  domain : PhysicalDomain d q
  interior : pc_inf d q ∈ Set.Ioo (0 : ℝ) 1
  subcritical : ∀ p : ℝ, 0 < p → p < pc_inf d q →
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      W d q (n + 2) p ≤ K / (((n + 2 : ℕ) : ℝ) ^ 2)

theorem seq_root_spec {d q : ℕ} (hf : FiniteFKFacts d q) (n : ℕ) :
    pc_seq d q n ∈ Set.Ioo (0 : ℝ) 1 ∧
      W d q (n + 2) (pc_seq d q n) = (1 : ℝ) / (n + 2 : ℕ) := by
  obtain ⟨r, hr, hw⟩ := hf.rootExists (n + 2) (n + 2) (by omega) (by omega)
  have heq : pc_seq d q n = r := by
    exact pc_root_eq_of_root (hf.strictMono (n + 2) (by omega)) hr hw
  rw [heq]
  exact ⟨hr, hw⟩

theorem theta_mono {d q : ℕ} (hf : FiniteFKFacts d q) :
    MonotoneOn (theta_wired d q) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  apply le_csInf
  · exact ⟨W d q 1 b, ⟨0, rfl⟩⟩
  · rintro y ⟨n, rfl⟩
    exact (theta_le_W d q ha n).trans
      ((hf.strictMono (n + 1) (by omega)).monotoneOn ha hb hab)

theorem theta_one {d q : ℕ} (hf : FiniteFKFacts d q) :
    theta_wired d q 1 = 1 := by
  apply le_antisymm
  · have h := theta_le_W d q (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) 0
    simpa using h.trans (hf.full 0).le
  · apply le_csInf
    · exact ⟨W d q 1 1, ⟨0, rfl⟩⟩
    · rintro y ⟨n, rfl⟩
      exact (hf.full n).ge

theorem percolatingParameters_nonempty {d q : ℕ} (hf : FiniteFKFacts d q) :
    (percolatingParameters d q).Nonempty := by
  refine ⟨1, ⟨by norm_num, ?_⟩⟩
  rw [theta_one hf]
  norm_num

/-- Positivity above the physical infimum is derived, not separately supplied. -/
theorem theta_pos_above_pc {d q : ℕ} (hf : FiniteFKFacts d q)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hpc : pc_inf d q < b) :
    0 < theta_wired d q b := by
  by_contra hnot
  have hnonpos : theta_wired d q b ≤ 0 := le_of_not_gt hnot
  have hbound : b ≤ pc_inf d q := by
    apply le_csInf (percolatingParameters_nonempty hf)
    intro p hp
    by_contra hnotle
    have hpb : p < b := lt_of_not_ge hnotle
    have hmono := theta_mono hf hp.1 hb hpb.le
    have hpos := hp.2
    linarith
  exact (not_le_of_gt hpc) hbound

/-- Below pc the exact diagonal root is eventually above every fixed test. -/
theorem eventually_above_subcritical {d q : ℕ}
    (hf : FiniteFKFacts d q) (hs : FKSharpnessFacts d q)
    {a : ℝ} (ha : a < pc_inf d q) :
    ∃ N : ℕ, ∀ n ≥ N, a < pc_seq d q n := by
  by_cases ha0 : a ≤ 0
  · refine ⟨0, ?_⟩
    intro n _
    exact ha0.trans_lt (seq_root_spec hf n).1.1
  · have hap : 0 < a := lt_of_not_ge ha0
    have ha1 : a < 1 := ha.trans hs.interior.2
    obtain ⟨K, hK, hdecay⟩ := hs.subcritical a hap ha
    obtain ⟨N, hN⟩ := exists_nat_gt K
    refine ⟨N, ?_⟩
    intro n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hR : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have hKR : K < ((n + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hR2 : (0 : ℝ) < (((n + 2 : ℕ) : ℝ) ^ 2) := by positivity
    have hsmall : K / (((n + 2 : ℕ) : ℝ) ^ 2) <
        (1 : ℝ) / (n + 2 : ℕ) := by
      apply (div_lt_div_iff₀ hR2 hR).2
      have hmul := mul_lt_mul_of_pos_right hKR hR
      nlinarith
    have hWlt := (hdecay n).trans_lt hsmall
    obtain ⟨hr, hw⟩ := seq_root_spec hf n
    by_contra hnot
    have hrootle : pc_seq d q n ≤ a := le_of_not_gt hnot
    have hmono := (hf.strictMono (n + 2) (by omega)).monotoneOn
      ⟨hr.1.le, hr.2.le⟩ ⟨hap.le, ha1.le⟩ hrootle
    rw [hw] at hmono
    exact (not_lt_of_ge hmono) hWlt

/-- Above pc the root is eventually below every fixed test, including at jumps. -/
theorem eventually_below_supercritical {d q : ℕ}
    (hf : FiniteFKFacts d q) (hs : FKSharpnessFacts d q)
    {b : ℝ} (hb : pc_inf d q < b) :
    ∃ N : ℕ, ∀ n ≥ N, pc_seq d q n < b := by
  by_cases hb1 : 1 ≤ b
  · refine ⟨0, ?_⟩
    intro n _
    exact (seq_root_spec hf n).1.2.trans_le hb1
  · have hb_lt : b < 1 := lt_of_not_ge hb1
    have hb_pos : 0 < b := hs.interior.1.trans hb
    have htheta := theta_pos_above_pc hf ⟨hb_pos.le, hb_lt.le⟩ hb
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℝ) / theta_wired d q b)
    refine ⟨N, ?_⟩
    intro n hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hR : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have hlarge : (1 : ℝ) / theta_wired d q b < (n + 2 : ℕ) := by
      push_cast
      linarith
    have hsmall : (1 : ℝ) / (n + 2 : ℕ) < theta_wired d q b := by
      apply (div_lt_iff₀ hR).2
      have hmul := (div_lt_iff₀ htheta).1 hlarge
      nlinarith
    have hfloor : theta_wired d q b ≤ W d q (n + 2) b := by
      simpa [Nat.add_assoc] using theta_le_W d q ⟨hb_pos.le, hb_lt.le⟩ (n + 1)
    have hWgt := hsmall.trans_le hfloor
    obtain ⟨hr, hw⟩ := seq_root_spec hf n
    by_contra hnot
    have hle : b ≤ pc_seq d q n := le_of_not_gt hnot
    have hmono := (hf.strictMono (n + 2) (by omega)).monotoneOn
      ⟨hb_pos.le, hb_lt.le⟩ ⟨hr.1.le, hr.2.le⟩ hle
    rw [hw] at hmono
    exact (not_lt_of_ge hmono) hWgt

/-- Exact convergence to the physically defined wired infimum, given FK facts. -/
theorem pc_seq_converges {d q : ℕ}
    (hf : FiniteFKFacts d q) (hs : FKSharpnessFacts d q) :
    ConvergesTo (pc_seq d q) (pc_inf d q) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := eventually_above_subcritical hf hs
    (a := pc_inf d q - ε) (by linarith)
  obtain ⟨N₂, h₂⟩ := eventually_below_supercritical hf hs
    (b := pc_inf d q + ε) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hlo := h₁ n ((le_max_left _ _).trans hn)
  have hhi := h₂ n ((le_max_right _ _).trans hn)
  rw [abs_lt]
  constructor <;> linarith

/-- Requested equality, with its remaining FK dependencies fully explicit. -/
theorem pc_inf_eq_pc_theo {d q : ℕ}
    (hf : FiniteFKFacts d q) (hs : FKSharpnessFacts d q) :
    pc_inf d q = pc_theo d q :=
  (pc_theo_eq_of_converges (pc_seq_converges hf hs)).symm

end
end PCD.IntegerFK
