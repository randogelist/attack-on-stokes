import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Level

/-!
# Cofinal descent

The literal branch starts with a continuation carried by the label.
Only the late tower fields need completed functions, and only the
punctured plane is used for the relative factor.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.SplitPNT

open TheEndOfRH LanglandsAssembly NumberField Infrastructure WX02.ClassTest

/-- A Galois extension of the rationals. -/
structure Level where
  K : Type
  [fld : Field K]
  [nf : NumberField K]
  [gal : IsGalois ℚ K]

attribute [instance] Level.fld Level.nf Level.gal

/-- A nested sequence cofinal for embeddings. No common cutoff in K. -/
structure Tower where
  stage : ℕ → Level
  nested : ∀ j, Nonempty ((stage j).K →ₐ[ℚ] (stage (j+1)).K)
  occurs : ∀ (K : Type) [Field K] [NumberField K],
    ∃ j : ℕ, Nonempty (K →ₐ[ℚ] (stage j).K)

/-- One occurrence and the successor embeddings give the full tail. -/
theorem Tower.covers (T : Tower) (K : Type) [Field K] [NumberField K] :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → Nonempty (K →ₐ[ℚ] (T.stage j).K) := by
  obtain ⟨J, hJ⟩ := T.occurs K
  refine ⟨J, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hJ
  | succ j _ ih =>
    obtain ⟨i⟩ := ih
    obtain ⟨u⟩ := T.nested j
    exact ⟨u.comp i⟩

/-- Classical suppliers, kept apart from the prime estimate. -/
structure FieldBackground : Prop where
  complete : ∀ (K : Type) [Field K] [NumberField K], Nonempty (FieldCompletion K)
  aramata : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L], (K →ₐ[ℚ] L) → ∃ q : ℂ → ℂ, Differentiable ℂ q ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * q s

/-- The factor may be singular at 1. It is never evaluated by division. -/
def PuncturedFactor (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] :
    Prop :=
  ∃ q : ℂ → ℂ, DifferentiableOn ℂ q ({1}ᶜ : Set ℂ) ∧
    ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta K s * q s

/-- This condition is independent of which levels satisfy the PNT.
The threshold can depend on K. It need only hold after that threshold
for fields that already have a literal representative. -/
def TowerBackground (T : Tower) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ Embedded K →
    Nonempty (DedekindContinuation K) → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      (K →ₐ[ℚ] (T.stage j).K) →
      Nonempty (FieldCompletion (T.stage j).K) ∧ PuncturedFactor K (T.stage j).K

theorem FieldBackground.onTower (data : FieldBackground) (T : Tower) :
    TowerBackground T := by
  intro K fld nf _hem _hd
  refine ⟨0, ?_⟩
  intro j _hj i
  obtain ⟨q, hq, he⟩ := data.aramata K (T.stage j).K i
  exact ⟨data.complete (T.stage j).K, q, hq.differentiableOn, he⟩

theorem FieldBackground.continuations (data : FieldBackground) :
    AllDedekindContinuationsExist := by
  intro K fld nf
  obtain ⟨D⟩ := data.complete K
  exact ⟨D.continuation⟩

def exponent (j : ℕ) : ℝ := 1/2 + 1 / (j : ℝ)

def UnboundedLevels (P : ℕ → Prop) : Prop :=
  ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ 3 ≤ j ∧ P j

/-- §131.1. At each successful level the estimate holds on a full tail. -/
def CX_PNT_SPLIT (T : Tower) : Prop :=
  UnboundedLevels (fun j => SharpAt (T.stage j).K (exponent j))

/-- §135.1. This is a separate sufficient input, used alone. -/
def CX_PNT_SPLIT_FOURTH (T : Tower) : Prop :=
  UnboundedLevels (fun j => FourthAt (T.stage j).K (exponent j))

def MeanLevels (T : Tower) : Prop :=
  UnboundedLevels (fun j => MeanLower (fieldError (T.stage j).K) (exponent j))

theorem exponent_range {j : ℕ} (hj : 3 ≤ j) :
    1/2 < exponent j ∧ exponent j < 1 := by
  have h3 : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := by linarith
  unfold exponent
  constructor
  · exact lt_add_of_pos_right _ (one_div_pos.mpr hp)
  · linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) h3]

/-- The witness level is unchanged. No uniformity in j is used. -/
theorem fourth_of_split {T : Tower} (cx : CX_PNT_SPLIT T) :
    CX_PNT_SPLIT_FOURTH T := by
  intro J
  obtain ⟨j, hJ, hj, h⟩ := cx J
  have h0 := (exponent_range hj).1
  exact ⟨j, hJ, hj, sharp_fourth (T.stage j).K (by linarith) h⟩

theorem sharp_levels {T : Tower} (cx : CX_PNT_SPLIT T) : MeanLevels T := by
  intro J
  obtain ⟨j, hJ, hj, h⟩ := cx J
  have h0 := (exponent_range hj).1
  exact ⟨j, hJ, hj, sharp_mean (T.stage j).K (by linarith) h⟩

/-- Fix the field and the desired real boundary before selecting a level. -/
theorem select_level_after {T : Tower} (good : MeanLevels T) (J₀ : ℕ)
    (K : Type) [Field K] [NumberField K] {b : ℝ} (hb : 1/2 < b) :
    ∃ j : ℕ, J₀ ≤ j ∧ 3 ≤ j ∧ exponent j < b ∧ Nonempty (K →ₐ[ℚ] (T.stage j).K) ∧
      MeanLower (fieldError (T.stage j).K) (exponent j) := by
  obtain ⟨J, hJ⟩ := T.covers K
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
  obtain ⟨j, hmax, hj, hm⟩ := good (max J₀ (max J (n+1)))
  have hj₀ := (le_max_left J₀ (max J (n+1))).trans hmax
  have hjm := (le_max_right J₀ (max J (n+1))).trans hmax
  have hjJ := (le_max_left J (n+1)).trans hjm
  have hjn' := (le_max_right J (n+1)).trans hjm
  have hjn : (n : ℝ) + 1 ≤ j := by
    exact_mod_cast hjn'
  have he := (one_div_le_one_div_of_le (by positivity) hjn).trans_lt hn
  refine ⟨j, hj₀, hj, ?_, hJ j hjJ, hm⟩
  unfold exponent
  linarith only [he]

theorem select_level {T : Tower} (good : MeanLevels T)
    (K : Type) [Field K] [NumberField K] {b : ℝ} (hb : 1/2 < b) :
    ∃ j : ℕ, 3 ≤ j ∧ exponent j < b ∧ Nonempty (K →ₐ[ℚ] (T.stage j).K) ∧
      MeanLower (fieldError (T.stage j).K) (exponent j) := by
  obtain ⟨j, _, h⟩ := select_level_after good 0 K hb
  exact ⟨j, h⟩

/-- Multiplication of continuations transfers a zero even at a common zero. -/
theorem transfer_of_factor
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (fac : PuncturedFactor K L) (D : DedekindContinuation K) (U : DedekindContinuation L)
    {s : ℂ} (hs : InCriticalStrip s) (hz : D.value s = 0) : U.value s = 0 := by
  obtain ⟨q, hq, he⟩ := fac
  let V : DedekindContinuation L := {
    value := fun z => D.value z * q z
    holomorphic := D.holomorphic.mul hq
    euler_agreement := fun z h => by rw [D.euler_agreement z h, he z h] }
  rw [U.eq_of_strip V hs]
  change D.value s * q s = 0
  rw [hz, zero_mul]

theorem transfer_zero (data : FieldBackground)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
    (i : K →ₐ[ℚ] L) (D : DedekindContinuation K) (U : DedekindContinuation L)
    {s : ℂ} (hs : InCriticalStrip s) (hz : D.value s = 0) : U.value s = 0 := by
  obtain ⟨q, hq, he⟩ := data.aramata K L i
  exact transfer_of_factor ⟨q, hq.differentiableOn, he⟩ D U hs hz

/-- Both sides of the strip are controlled at the same successful level. -/
theorem strip_window {K : Type} [Field K] [NumberField K]
    (D : FieldCompletion K) {a : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1)
    (low : MeanLower (fieldError K) a) {s : ℂ} (hs : InCriticalStrip s)
    (hz : D.continuation.value s = 0) : s.re ≤ a ∧ 1 - s.re ≤ a := by
  have hv : D.value s = 0 := by
    by_contra hn
    change cleared (fun z => D.value (z + 1/2)) D.gamma s / (s - 1) = 0 at hz
    simp only [cleared, sub_add_cancel] at hz
    exact (div_ne_zero (div_ne_zero (mul_ne_zero hn
      (inv_ne_zero (gammaProd_ne_zero D.shifts hs.1))) (Complex.exp_ne_zero _))
      (sub_ne_zero.mpr (strip_avoids_pole hs))) hz
  obtain ⟨ε, _, he⟩ := D.equation
  have hr : D.value (1 - star s) = 0 := by
    rw [he s, hv, star_zero, mul_zero]
  constructor
  · exact le_of_not_gt fun h => level_nonzero K D ha ha1 low h hv
  · apply le_of_not_gt
    intro h
    have h' : a < (1 - star s).re := by
      simpa only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re] using h
    exact level_nonzero K D ha ha1 low h' hr

/-- Only use a continuation that the literal label already supplies.
The project's cyclotomic descent discharges embedded fields directly. -/
theorem represented_line {T : Tower} (data : TowerBackground T)
    (good : MeanLevels T) {K : Type} [Field K] [NumberField K]
    (D : DedekindContinuation K) (s : ℂ) (hs : InCriticalStrip s)
    (hz : D.value s = 0) : s.re = (1:ℝ)/2 := by
  by_cases hem : Embedded K
  · exact (Embedded.field hem).2 D s hs hz
  obtain ⟨J, tail⟩ := data K hem ⟨D⟩
  by_contra hne
  have hb : (1:ℝ)/2 < max s.re (1 - s.re) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left h
  obtain ⟨j, hjJ, hj, he, ⟨i⟩, hm⟩ := select_level_after good J K hb
  obtain ⟨⟨U⟩, fac⟩ := tail j hjJ i
  have hu := transfer_of_factor fac D U.continuation hs hz
  obtain ⟨ha, ha1⟩ := exponent_range hj
  obtain ⟨h₁, h₂⟩ := strip_window U ha.le ha1 hm hs hu
  exact (not_lt_of_ge (max_le h₁ h₂)) he

theorem literal_of_means {T : Tower} (data : TowerBackground T) (good : MeanLevels T) :
    REPRESENTED_DEDEKIND_RH literalDedekindFamily := by
  intro L s hz
  change InCriticalStrip s ∧ L.val s = 0 at hz
  obtain ⟨K, f, nf, D, hD⟩ := L.property
  letI : Field K := f
  letI : NumberField K := nf
  apply represented_line data good D s hz.1
  rw [hD]
  exact hz.2

theorem fields_with_existence {T : Tower} (data : TowerBackground T)
    (good : MeanLevels T) (ex : AllDedekindContinuationsExist) : ALL_FIELD_DEDEKIND_RH :=
  ALL_FIELD_DEDEKIND_OF_LITERAL ex (literal_of_means data good)

theorem all_fields_of_means (data : FieldBackground) {T : Tower}
    (good : MeanLevels T) : ALL_FIELD_DEDEKIND_RH :=
  fields_with_existence (data.onTower T) good data.continuations

theorem all_fields_of_split (data : FieldBackground) {T : Tower}
    (cx : CX_PNT_SPLIT T) : ALL_FIELD_DEDEKIND_RH :=
  all_fields_of_means data (sharp_levels cx)

end Secondgen.Admission.OddURH.SplitPNT

end
