import FRONTIER10B.Spine.C10Coercive
import FRONTIER10B.Spine.Prefix
import FRONTIER10B.Spine.C10Spectrum
import FRONTIER10B.Spine.C10Dual

/-! A fit controls smaller sizes directly. In the converse, a distant pass
pays for strict positivity on the requested block after a small constant
shift. This avoids passing a singular Gram matrix to the spectral step. -/
set_option autoImplicit false
namespace FRONTIER10B.C10

open URHConditional URHConditional.Registry URHConditional.StageOne
open URHConditional.S01Core TheEndOfRH

variable {m n : ℕ} {F : RHFamilyData}

private theorem shift_pairing (f : ℕ → ℚ) (ε : ℚ) (v : Fin n → ℚ) :
    pairing (fun i => f i + ε) v =
    pairing f v + ε * pairing (fun _ => 1) v := by
  unfold pairing
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold entry
  ring

theorem shifted_strict {c : Code} {ε : ℚ} (h : Pass c m) (hnm : n ≤ m)
    (he : 0 < ε) (hgap : ((m : ℚ)⁻¹)^2 < ε * cauchyConstant n)
    (v : Fin n → ℚ) (hv : v ≠ 0) :
    0 < pairing (fun i => sample c m i + ε) v := by
  have hb := block_nonneg h hnm v
  unfold block at hb
  rw [separate_diag] at hb
  obtain ⟨i, hi⟩ : ∃ i : Fin n, v i ≠ 0 := by
    by_contra! hzero
    exact hv (funext hzero)
  have hepos : 0 < ∑ j, v j ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hconst := mul_le_mul_of_nonneg_left ((cauchy_bound n).2 v) he.le
  rw [shift_pairing]
  linarith only [hb, hconst, mul_lt_mul_of_pos_right hgap hepos]

def allowance (n : ℕ) : ℚ := 1/4 * (1 / (n : ℚ)^3)

/-- One sufficiently late pass produces a fit at the requested size.
The threshold uses only n and the explicit rational Cauchy constant. -/
theorem slack_of_late_pass (u : Row) (hs : Size u) (hn : u.cutoff ≤ n)
    (hm : 2*n ≤ m) (gap : ((m : ℚ)⁻¹)^2 < allowance n * cauchyConstant n)
    (h : Pass u.code m) : ∃ p : Atoms n, Accept u.code n (23/12) p := by
  have hn2 : 2 ≤ n := (max_le_iff.mp hn).1
  have hn0 : 0 < n := by omega
  have he : 0 < allowance n := by unfold allowance; positivity
  have hnm : n ≤ m := by omega
  have hr := real_rep_of_strict (shifted_strict h hnm he gap)
  obtain ⟨p,hp,ha⟩ := approx hr he
  refine ⟨p, hn0, hp, ?_⟩
  intro i
  have hmn : 2 * (n : ℚ) ≤ m := by exact_mod_cast hm
  have h3 : 1 / (m : ℚ)^3 ≤ 1/8 * (1 / (n : ℚ)^3) := by
    calc
      _ ≤ 1 / (2 * (n : ℚ))^3 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) hmn 3)
      _ = _ := by field_simp <;> ring
  have h₁ : |sample u.code n i.val - sample u.code m i.val| ≤
      17/12 * (1 / (n : ℚ)^3) := by
    refine (compare_samples u hs hn hnm i.val).trans ?_
    calc
      _ ≤ 4/3 * (1 / (n : ℚ)^3) + 2/3 * (1/8 * (1 / (n : ℚ)^3)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by norm_num))
      _ = _ := by ring
  have h₂ : |sample u.code m i.val + allowance n - model p i.val| ≤ allowance n := ha i
  have hshift : |sample u.code m i.val - (sample u.code m i.val + allowance n)| =
      allowance n := by
    rw [show sample u.code m i.val - (sample u.code m i.val + allowance n) =
          -(allowance n) by ring, abs_neg, abs_of_pos he]
  calc
    _ ≤ |sample u.code n i.val - sample u.code m i.val| +
        |sample u.code m i.val - model p i.val| := abs_sub_le _ _ _
    _ ≤ 17/12 * (1 / (n : ℚ)^3) + (allowance n + allowance n) := by
      refine add_le_add h₁ ?_
      exact (abs_sub_le _ (sample u.code m i.val + allowance n) _).trans
        (add_le_add hshift.le h₂)
    _ = _ := by unfold allowance; ring

/-- A prescribed block needs only one large enough donor. -/
theorem slack_of_cofinal (u : Row) (hs : Size u) (h : Cofinal u)
    (hn : u.cutoff ≤ n) : ∃ p : Atoms n, Accept u.code n (23/12) p := by
  have hn2 : 2 ≤ n := (max_le_iff.mp hn).1
  have hn0 : 0 < n := by omega
  have hpos : 0 < allowance n * cauchyConstant n :=
    mul_pos (by unfold allowance; positivity) (cauchy_bound n).1
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (allowance n * cauchyConstant n))
  obtain ⟨m,hm,hpass⟩ := h (max (2*n) N)
  obtain ⟨hmn,hNm⟩ := max_le_iff.mp hm
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmp : (0 : ℚ) < m := by linarith
  have hbound : 1 / (allowance n * cauchyConstant n) < (m : ℚ)^2 := by
    have hNm' : (N : ℚ) ≤ m := by exact_mod_cast hNm
    have hsq : (m : ℚ) ≤ (m : ℚ)^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right hmp.le hm1
    exact hN.trans_le (hNm'.trans hsq)
  refine slack_of_late_pass u hs hn hmn ?_ hpass
  rw [inv_pow, ← one_div, div_lt_iff₀ (pow_pos hmp 2)]
  exact lt_of_lt_of_eq ((div_lt_iff₀ hpos).mp hbound) (mul_comm _ _)

theorem fit_of_cofinal (u : Row) (hs : Size u) (h : Cofinal u)
    (hn : u.cutoff ≤ n) : Fit u.code n := by
  obtain ⟨p,hp⟩ := slack_of_cofinal u hs h hn
  refine ⟨n, le_rfl, p, hp.1, hp.2.1, ?_⟩
  intro i
  exact (hp.2.2 i).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

def AllFits (u : Row) : Prop := ∀ n, u.cutoff ≤ n → Fit u.code n

def UnboundedFits (u : Row) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ u.cutoff ≤ n ∧ Fit u.code n

theorem unbounded_of_all {u : Row} (h : AllFits u) : UnboundedFits u := by
  intro M
  exact ⟨max M u.cutoff, le_max_left _ _, le_max_right _ _, h _ (le_max_right _ _)⟩

theorem cofinal_of_unbounded {u : Row} (h : UnboundedFits u) : Cofinal u := by
  intro M
  obtain ⟨n,hn,_,hp⟩ := h M
  exact ⟨n,hn,(fit_sound hp).2⟩

theorem cofinal_iff_all_fits (u : Row) (hs : Size u) :
    Cofinal u ↔ AllFits u :=
  ⟨fun h _ hn => fit_of_cofinal u hs h hn,
   fun h => cofinal_of_unbounded (unbounded_of_all h)⟩

theorem cofinal_iff_unbounded_fits (u : Row) (hs : Size u) :
    Cofinal u ↔ UnboundedFits u :=
  ⟨fun h => unbounded_of_all ((cofinal_iff_all_fits u hs).mp h), cofinal_of_unbounded⟩

/-- All indices of the actual code family, including the zeta anchor. -/
def CofinalFit (C : ℕ → Code) : Prop :=
  ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ Fit (C r) m

theorem partA_of_cofinalFit {C : ℕ → Code} (h : CofinalFit C) : PartA C := by
  intro r M
  obtain ⟨m,hm,hp⟩ := h r M
  exact ⟨m,hm,(fit_sound hp).2⟩

/-- No degree versus bias comparison is needed for fitting a fixed source.
The providers select the same arithmetic data in both directions. -/
theorem stage_one_iff (P : Providers F)
    (hs : ∀ a, Size (source P a)) :
    StageOne.Goal P ↔ ∀ a, UnboundedFits (source P a) := by
  have hd : Descent (source P) := fun a => row_descent (source P a) (hs a)
  change PartA (full P) ↔ _
  rw [full_iff P hd]
  constructor
  · intro h a
    apply (cofinal_iff_unbounded_fits (source P a) (hs a)).mp
    intro M
    exact ⟨max M (source P a).cutoff, le_max_left _ _, h a _ (le_max_right _ _)⟩
  · intro h a
    exact hd a (cofinal_of_unbounded (h a))

end FRONTIER10B.C10
