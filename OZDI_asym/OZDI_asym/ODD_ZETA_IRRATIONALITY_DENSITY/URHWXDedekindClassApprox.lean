import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassModel
import Mathlib.Order.Filter.Finite

/-!
# WX-02. Approximate character fits and a fixed finite set of labels

At an unbounded set of lengths N one may choose a new character and
a new row of the same finite list. The strict test through B forces
each sufficiently accurate fit for a passing row to use the trivial
character. The vanishing error then determines each positive coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter TheEndOfRH
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {a b : ℕ → ℂ}

def error (a b : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ‖a n / (n : ℂ) ^ 2 - b n / (n : ℂ) ^ 2‖

theorem sample_error {B N : ℕ} (h : B ≤ N) :
    ‖sample a B - sample b B‖ ≤ error a b N := by
  unfold sample error
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
  intro i hi
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_Icc.mpr ⟨hl, hu.trans h⟩

theorem entry_error {n N : ℕ} (hn : n ≠ 0) (hN : n ≤ N) :
    ‖a n / (n : ℂ) ^ 2 - b n / (n : ℂ) ^ 2‖ ≤ error a b N := by
  unfold error
  exact Finset.single_le_sum (f := fun i : ℕ =>
    ‖a i / (i : ℂ) ^ 2 - b i / (i : ℂ) ^ 2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, hN⟩)

def Fits (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ) (N : ℕ) : Prop :=
  ∃ χ : ClassCharacter K, error a (coefficient χ) N ≤ ((N : ℝ) + 1)⁻¹

def Approx (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ) : Prop :=
  ∃ᶠ N : ℕ in atTop, Fits K a N

/-- An explicit budget below which a nontrivial fit is impossible. -/
theorem trivial_of_error {χ : ClassCharacter K} {N : ℕ} {e : ℝ}
    (hN : cutoff K ≤ N) (he : error a (coefficient χ) N ≤ e)
    (ht : e < ‖sample a (cutoff K)‖ + margin K -
      ‖sample (WX01.idealCounts K) (cutoff K)‖) : χ = 1 := by
  have hb := certified_lower ((sample_error (a := a) (b := coefficient χ) hN).trans he)
  refine (pass_iff (a := coefficient χ) (χ := χ) (fun _ _ => rfl)).mp ?_
  unfold Pass
  linarith

theorem approx_iff (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ) :
    Approx K a ∧ Pass K a ↔ Same a (WX01.idealCounts K) := by
  constructor
  · rintro ⟨h, ht⟩ n hn
    unfold Approx at h
    unfold Pass at ht
    have hbudget : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) (g := fun N => (N : ℝ) + 1)
          (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
    have hl := hbudget.eventually (gt_mem_nhds (sub_pos.mpr ht))
    have he : ∃ᶠ N : ℕ in atTop,
        ‖a n / (n : ℂ) ^ 2 - WX01.idealCounts K n / (n : ℂ) ^ 2‖ ≤ ((N : ℝ) + 1)⁻¹ := by
      refine (h.and_eventually (hl.and
        ((eventually_ge_atTop (cutoff K)).and (eventually_ge_atTop n)))).mono ?_
      rintro N ⟨⟨χ, hχ⟩, hδ, hB, hN⟩
      have htχ := trivial_of_error hB hχ hδ
      subst χ
      rw [ideal_counts K n hn]
      exact (entry_error (a := a) (b := coefficient (1 : ClassCharacter K)) hn hN).trans hχ
    have hzero : ‖a n / (n : ℂ) ^ 2 - WX01.idealCounts K n / (n : ℂ) ^ 2‖ ≤ 0 :=
      le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hbudget he
    have hv := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
    exact (div_left_inj' (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0))).mp hv
  · intro h
    obtain ⟨⟨χ, hχ⟩, hp⟩ := (checked_iff K a).mpr h
    refine ⟨?_, hp⟩
    unfold Approx
    refine (Eventually.of_forall fun N => ?_).frequently
    refine ⟨χ, ?_⟩
    have herr : error a (coefficient χ) N = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hχ i (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1), sub_self, norm_zero]
    rw [herr]
    positivity

def Lists (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ (m : ℕ) (rows : Fin m → Row H), ∃ᶠ N : ℕ in atTop,
      ∃ i ∈ (Finset.univ : Finset (Fin m)), Pass K (rows i).coeff ∧ Fits K (rows i).coeff N

theorem lists_iff (H : StripLFamily) : Lists H ↔ Supply H := by
  constructor
  · intro h K f nf hK
    obtain ⟨m, rows, hl⟩ := h K hK
    obtain ⟨i, _, hi⟩ := (frequently_exists_finset Finset.univ).mp hl
    have ha : Approx K (rows i).coeff := hi.mono fun _ hr => hr.2
    obtain ⟨_, hp, _⟩ := hi.exists
    exact ⟨rows i, (checked_iff K _).mpr ((approx_iff K _).mp ⟨ha, hp⟩)⟩
  · intro h K f nf hK
    obtain ⟨r, hr⟩ := h K hK
    obtain ⟨ha, hp⟩ := (approx_iff K _).mpr ((checked_iff K _).mp hr)
    refine ⟨1, fun _ => r, ?_⟩
    unfold Approx at ha
    exact ha.mono fun _ hN => ⟨(0 : Fin 1), Finset.mem_univ _, hp, hN⟩

def altered (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  WX01.idealCounts K n + if n = cutoff K + 1 then 1 else 0

/-- The finite inequality alone gives no control beyond B. -/
theorem cutoff_alone (K : Type) [Field K] [NumberField K] :
    Pass K (altered K) ∧ ¬ Member K (altered K) := by
  have h : sample (altered K) (cutoff K) = sample (WX01.idealCounts K) (cutoff K) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hi := (Finset.mem_Icc.mp hn).2
    simp [altered, show n ≠ cutoff K + 1 by omega]
  have hp : Pass K (altered K) := by
    rw [Pass, h]
    exact lt_add_of_pos_right _ (margin_pos K)
  refine ⟨hp, fun hm => ?_⟩
  have he := (checked_iff K _).mp ⟨hm, hp⟩ (cutoff K + 1) (Nat.succ_ne_zero _)
  simpa [altered] using he

#print axioms sample_error
#print axioms trivial_of_error
#print axioms approx_iff
#print axioms lists_iff
#print axioms cutoff_alone

end Secondgen.Admission.OddURH.WX02.ClassTest

end
