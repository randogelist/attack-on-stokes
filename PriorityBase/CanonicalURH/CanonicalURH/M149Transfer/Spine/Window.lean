import CanonicalURH.M149Transfer.Spine.Grid

/-! Equations (83), (87) and (88) on one row and one integer height. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer

def Allowed (L : ℕ) : Prop := 2 ≤ L ∧ Even L
abbrev Window := (L : ℕ) → Blocks L

namespace Window

def Budget83 (W : Window) : Prop :=
  ∃ C : ℝ, ∀ J : ℕ, 1 ≤ J → ∃ L : ℕ, Allowed L ∧ L ≤ 2*J ∧
    (L : ℝ) + (W L).score J ≤ C

def Fixed (W : Window) : Prop :=
  ∃ L : ℕ, Allowed L ∧ ∃ C : ℝ, ∀ J : ℕ, 1 ≤ J → (W L).score J ≤ C

def Rate87 (W : Window) : Prop :=
  ∃ L : ℕ, Allowed L ∧ Sublog (W L).score

def Split88 (W : Window) : Prop :=
  ∃ L : ℕ, Allowed L ∧ PolyCap (W L).mu ∧ SmallOften (W L).mu ∧
    SubquadraticOften (W L).score

def Spectral (W : Window) : Prop :=
  ∃ L : ℕ, Allowed L ∧ PolyCap (W L).mu ∧ SmallOften (W L).mu

def Small86 (W : Window) : Prop :=
  ∃ L : ℕ, Allowed L ∧ SubquadraticOften (W L).score

variable {W : Window}

/-- Finite intersection of failure sets, using common multiples of grid sizes. -/
private theorem common_failure {C : ℝ}
    (h : ∀ L, Allowed L → ∃ j : ℕ, 1 ≤ j ∧ C < (W L).score j)
    (s : Finset ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ L ∈ s, Allowed L → C < (W L).score k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k,hk,hbad⟩ := ih
    by_cases ha : Allowed a
    · obtain ⟨j,hj,hjbad⟩ := h a ha
      have hprod : 1 ≤ k*j := by
        have hpos : 0 < k*j := Nat.mul_pos hk hj
        exact hpos
      refine ⟨k*j,hprod,?_⟩
      intro L hL hgood
      rcases Finset.mem_insert.mp hL with hEq | hL
      · subst L
        exact hjbad.trans_le ((W a).score_refines hj hprod (dvd_mul_left _ _))
      · exact (hbad L hL hgood).trans_le
          ((W L).score_refines hk hprod (dvd_mul_right _ _))
    · refine ⟨k,hk,?_⟩
      intro L hL hgood
      rcases Finset.mem_insert.mp hL with rfl | hL
      · exact (ha hgood).elim
      · exact hbad L hL hgood

/-- The L penalty is essential. No compactness or analytic input occurs here. -/
theorem fixed_of_budget (h : Budget83 W) : Fixed W := by
  classical
  obtain ⟨C,hC⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt C
  by_contra hf
  have bad : ∀ L, Allowed L → ∃ j : ℕ, 1 ≤ j ∧ C < (W L).score j := by
    intro L hL
    by_contra! hno
    exact hf ⟨L,hL,C,hno⟩
  obtain ⟨k,hk,hbad⟩ := common_failure bad (Finset.range N)
  obtain ⟨L,hL,_,hcost⟩ := hC k hk
  have hsmall : (L : ℝ) < N := by linarith [(W L).score_nonneg k]
  have hmem : L ∈ Finset.range N := Finset.mem_range.mpr (by exact_mod_cast hsmall)
  have he := hbad L hmem hL
  linarith [show (0 : ℝ) ≤ L by positivity]

theorem budget_of_fixed (h : Fixed W) : Budget83 W := by
  obtain ⟨L,hL,C,hC⟩ := h
  let S := ∑ j ∈ Finset.range L, (W 2).score j
  refine ⟨max ((L : ℝ)+C) ((2 : ℝ)+S), ?_⟩
  intro J hJ
  by_cases hlarge : L ≤ J
  · exact ⟨L,hL,by omega, (add_le_add le_rfl (hC J hJ)).trans (le_max_left _ _)⟩
  · have hs : (W 2).score J ≤ S :=
      Finset.single_le_sum (f := fun j => (W 2).score j)
        (fun j _ => (W 2).score_nonneg j) (Finset.mem_range.mpr (by omega))
    refine ⟨2,⟨le_rfl,⟨1,rfl⟩⟩,by omega,?_⟩
    simpa using (show (2 : ℝ) + (W 2).score J ≤ max ((L : ℝ)+C) ((2 : ℝ)+S) from
      (add_le_add le_rfl hs).trans (le_max_right _ _))

theorem budget_iff_fixed : Budget83 W ↔ Fixed W :=
  ⟨fixed_of_budget, budget_of_fixed⟩

theorem rate_of_budget (h : Budget83 W) : Rate87 W := by
  obtain ⟨L,hL,_,hb⟩ := fixed_of_budget h
  exact ⟨L,hL,sublog_of_bound hb⟩

theorem rate_iff_limit : Rate87 W ↔
    ∃ L, Allowed L ∧ Filter.Tendsto
      (fun j : ℕ => (W L).score j / Real.log ((j : ℝ)+1)) Filter.atTop (nhds 0) := by
  constructor
  · rintro ⟨L,hL,h⟩
    exact ⟨L,hL,(sublog_iff_tendsto
      (Filter.Eventually.of_forall (W L).score_nonneg)).mp h⟩
  · rintro ⟨L,hL,h⟩
    exact ⟨L,hL,(sublog_iff_tendsto
      (Filter.Eventually.of_forall (W L).score_nonneg)).mpr h⟩

theorem split_of_rate (h : Rate87 W) : Split88 W := by
  obtain ⟨L,hL,hs⟩ := h
  exact ⟨L,hL,(W L).rates hs⟩

theorem split_parts (h : Split88 W) : Spectral W ∧ Small86 W := by
  obtain ⟨L,hL,hp,ho,hs⟩ := h
  exact ⟨⟨L,hL,hp,ho⟩,⟨L,hL,hs⟩⟩

def Quadratic (W : Window) : Prop :=
  ∀ L : ℕ, Allowed L → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ j : ℕ in Filter.atTop, c * (j : ℝ)^2 ≤ (W L).score j

theorem reject (h : Small86 W) (bad : Quadratic W) : False := by
  obtain ⟨L,hL,hs⟩ := h
  obtain ⟨c,hc,hg⟩ := bad L hL
  exact no_quadratic hs hc hg

end Window
end UniversalRHTransfer
end
