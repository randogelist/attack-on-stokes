import URHConditional.Spine.S01.PartA
import URHConditional.Spine.S01.Spine.Adapter
import URHConditional.Spine.S01.Spine.Bias

/-! Compare the two independently selected registries on original objects,
not by equating their natural-number indices. The two Dedekind choices
are deliberately distinguished. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.Full.Cross
open TheEndOfRH

variable {F : RHFamilyData}

/-- A comparison of the input arithmetic, with no positivity assumption. -/
structure Fits (r : Registry.Row) (e : EulerData) : Prop where
  coeff : e.coeff = r.coeff
  pole : e.pole = r.pole
  bias : r.bias ≤ e.bias

theorem Fits.digit {r : Registry.Row} {e : EulerData} (h : Fits r e) :
    r.code.digit = e.toCode.digit := by
  funext n j
  change ⌊(n : ℝ)^4 * r.coeff j⌋ = ⌊(n : ℝ)^4 * e.coeff j⌋
  rw [h.coeff]

theorem adapt_fits (E : Registry.Euler) : Fits E.row (adapt E).profile :=
  ⟨adapt_coeff E, adapt_pole E, adapt_bias E⟩

theorem character_fits (D : PrimitiveDirichletFactor) :
    Fits (Registry.dirichlet D) (character D) :=
  ⟨character_coeff D, character_pole D, character_bias D⟩

theorem adapt_pole_bound (E : Registry.Euler) :
    (adapt E).profile.pole ≤ (adapt E).profile.bias := by
  change E.pole ≤ 32 * (E.degree + E.conductor +
    (E.pole + ∑ i : Fin E.degree, ⌈Real.log (2 + ‖E.shifts i‖)⌉₊) + 1)
  omega

theorem all_poles (P : Registry.Providers F) :
    ∀ x, (profile (adaptProvider P) x).pole ≤ (profile (adaptProvider P) x).bias := by
  rintro ⟨tag,x⟩
  cases tag with
  | original => exact (character_parameters x).2
  | dirichlet => exact (character_parameters x).2
  | grand => exact adapt_pole_bound (P.grand x)
  | generalHecke => exact adapt_pole_bound (P.hecke x)
  | finiteHecke => exact adapt_pole_bound (P.finiteHecke x)
  | motivic => exact adapt_pole_bound (P.motivic x)
  | representedDedekind => exact (field_parameters x).2
  | literalDedekind => exact (field_parameters x).2

/-- All four provider tables have their own linear coefficient condition. -/
structure Sized (P : Registry.Providers F) : Prop where
  grand : ∀ x, (adapt (P.grand x)).Admissible
  hecke : ∀ x, (adapt (P.hecke x)).Admissible
  finiteHecke : ∀ x, (adapt (P.finiteHecke x)).Admissible
  motivic : ∀ x, (adapt (P.motivic x)).Admissible

def inputs (P : Registry.Providers F) (s : Sized P) : ArithmeticInputs F :=
  ⟨adaptProvider P, s.grand, s.hecke, s.finiteHecke, s.motivic⟩

theorem adapted_iff (P : Registry.Providers F) (s : Sized P) :
    PartATarget (adaptProvider P) ↔ Remaining (adaptProvider P) :=
  partATarget_iff_remaining _ (inputs P s).sizes (all_poles P)

def Covered (r : Registry.Row) : Prop := Controlled r.code (r.cutoff+1)

private theorem of_table (r : Registry.Row) (e : EulerData)
    (coef : e.coeff = r.coeff) (bd : e.Bounded) (hd : e.bound ≤ r.cutoff+1) :
    Covered r := by
  have he : r.code.digit = e.toCode.digit := by
    funext n j
    change ⌊(n : ℝ)^4 * r.coeff j⌋ = ⌊(n : ℝ)^4 * e.coeff j⌋
    rw [coef]
  have h := e.controlled bd
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · intro m a ha ham
    simp only [digitQ, he]
    refine (h.size m a ha ham).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right
      (show (e.bound : ℚ) ≤ ↑(r.cutoff+1) by exact_mod_cast hd) (by positivity)) le_rfl
  · simpa only [digitQ, he] using h.consistent

private theorem covers_euler (E : Registry.Euler) (h : (adapt E).Admissible) :
    Covered E.row := by
  apply of_table _ _ (adapt_coeff E) ((adapt E).bounded_of_admissible h)
  change E.degree+1 ≤ max 2 E.degree + 1
  omega

private theorem covers_character (D : PrimitiveDirichletFactor) :
    Covered (Registry.dirichlet D) :=
  of_table _ _ (character_coeff D) (character_bounded D) (Nat.succ_pos _)

private theorem covers_field (K : Type) [Field K] [NumberField K] :
    Covered (Registry.fieldRow K) := by
  have hd : (fieldData K).Bounded :=
    ⟨Nat.succ_pos _, field_bound_of_places K (primePlaces_le_finrank K)⟩
  apply of_table _ (fieldData K) rfl hd
  change Module.finrank ℚ K + 1 ≤ max 2 (Module.finrank ℚ K) + 1
  omega

private theorem covers_dedekind (x : LiteralDedekindValue) :
    Covered (Registry.dedekind x) := by
  let K := Classical.choose x.property
  let hK := Classical.choose_spec x.property
  let inst := Classical.choose hK
  let nf := Classical.choose (Classical.choose_spec hK)
  exact @covers_field K inst nf

private theorem covers_zeta : Covered Registry.zeta := by
  let e : EulerData := ⟨60, 1, 1, fun a => ArithmeticFunction.vonMangoldt a⟩
  have he : e.Bounded := by
    refine ⟨le_rfl, ?_⟩
    intro a ha
    change |ArithmeticFunction.vonMangoldt a| ≤ ((1 : ℕ) : ℝ) * (a : ℝ)
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Nat.cast_one, one_mul]
    have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_sub_one_of_pos ha').trans (sub_le_self _ (by norm_num)))
  exact of_table _ e rfl he (Nat.succ_pos _)

theorem covered (P : Registry.Providers F) (s : Sized P) :
    ∀ x, Covered (Registry.source P x) := by
  intro x
  cases x with
  | none => exact covers_zeta
  | some x =>
    obtain ⟨tag, y⟩ := x
    cases tag with
    | original => exact covers_character y
    | dirichlet => exact covers_character y
    | grand => exact covers_euler _ (s.grand y)
    | generalHecke => exact covers_euler _ (s.hecke y)
    | finiteHecke => exact covers_euler _ (s.finiteHecke y)
    | motivic => exact covers_euler _ (s.motivic y)
    | representedDedekind => exact covers_dedekind y
    | literalDedekind => exact covers_dedekind y

/-- Use a different representative for each desired dimension. -/
theorem source_passes (P : Registry.Providers F) (s : Sized P)
    (h : PartA (Registry.full P)) (x : Option (Registry.family F).Object) :
    Reaches (Registry.source P x).code := by
  intro M
  let R := Registry.source P
  let n := max M (max 2 ((R x).cutoff+1))
  have hl : max 2 ((R x).cutoff+1) ≤ n := le_max_right _ _
  obtain ⟨k, hk, _, same⟩ := Registry.finite_coverage R none x n
  have hc : Reaches (Registry.codes R none k) := h (k+1)
  have bd : Controlled (Registry.codes R none k) ((Registry.rows R none k).cutoff+1) :=
    covered P s (Registry.representative R none k)
  have hn : (Registry.rows R none k).cutoff+1 ≤ n := by
    rw [hk]
    exact (le_max_right _ _).trans hl
  exact ⟨n, le_max_left _ _, same.mp (hc.at_size bd n ((le_max_left _ _).trans hl) hn)⟩

/-- Independent of the chosen indices. Equality of completed functions
is not treated as definitional equality of their chosen presentations. -/
def FieldMatch : Prop :=
  ∀ x : LiteralDedekindValue, Fits (Registry.dedekind x) (fieldRow x)

theorem fits_by_tag (P : Registry.Providers F) (fields : FieldMatch) :
    ∀ x : (family F).Object, Fits (Registry.objectRow P x) (profile (adaptProvider P) x) := by
  rintro ⟨tag,x⟩
  cases tag with
  | original => exact character_fits x
  | dirichlet => exact character_fits x
  | grand => exact adapt_fits (P.grand x)
  | generalHecke => exact adapt_fits (P.hecke x)
  | finiteHecke => exact adapt_fits (P.finiteHecke x)
  | motivic => exact adapt_fits (P.motivic x)
  | representedDedekind => exact fields x
  | literalDedekind => exact fields x

/-- Any independently supplied matching assignment may be used. -/
theorem transfer (Q : Registry.Providers F) (P : Providers F)
    (s : Sized Q) (fits : ∀ x : (family F).Object,
      Fits (Registry.objectRow Q x) (profile P x))
    (h : PartA (Registry.full Q)) : PartATarget P := by
  apply (catalogue P).partA_of_all
  intro x
  have h0 : Reaches (Registry.objectRow Q x).code := source_passes Q s h (some x)
  have hc : Covered (Registry.objectRow Q x) := covered Q s (some x)
  have hf := fits x
  exact h0.raise_bias (d := (profile P x).toCode) hc hf.digit hf.pole.symm hf.bias

theorem transfer_adapted (Q : Registry.Providers F) (s : Sized Q)
    (fields : FieldMatch) (h : PartA (Registry.full Q)) :
    PartATarget (adaptProvider Q) :=
  transfer Q (adaptProvider Q) s (fits_by_tag Q fields) h

/-- A variant that uses direct passes of the chosen field rows and
therefore needs no equality between the two classical choices. -/
theorem transfer_with_fields (Q : Registry.Providers F) (s : Sized Q)
    (fields : ∀ x, Reaches (fieldRow x).toCode)
    (h : PartA (Registry.full Q)) : PartATarget (adaptProvider Q) := by
  have use_row (x : (family F).Object)
      (hf : Fits (Registry.objectRow Q x) (profile (adaptProvider Q) x)) :
      Reaches (profile (adaptProvider Q) x).toCode := by
    have h0 : Reaches (Registry.objectRow Q x).code := source_passes Q s h (some x)
    have hc : Covered (Registry.objectRow Q x) := covered Q s (some x)
    exact h0.raise_bias hc hf.digit hf.pole.symm hf.bias
  apply (catalogue (adaptProvider Q)).partA_of_all
  intro x
  change Reaches (profile (adaptProvider Q) x).toCode
  obtain ⟨tag,y⟩ := x
  cases tag with
  | representedDedekind => exact fields y
  | literalDedekind => exact fields y
  | original => apply use_row; exact character_fits y
  | dirichlet => apply use_row; exact character_fits y
  | grand => apply use_row; exact adapt_fits (Q.grand y)
  | generalHecke => apply use_row; exact adapt_fits (Q.hecke y)
  | finiteHecke => apply use_row; exact adapt_fits (Q.finiteHecke y)
  | motivic => apply use_row; exact adapt_fits (Q.motivic y)

end URHConditional.S01Core.Full.Cross
end

#print axioms URHConditional.S01Core.Full.Cross.adapted_iff
#print axioms URHConditional.S01Core.Full.Cross.source_passes
#print axioms URHConditional.S01Core.Full.Cross.transfer
#print axioms URHConditional.S01Core.Full.Cross.transfer_adapted
#print axioms URHConditional.S01Core.Full.Cross.transfer_with_fields
