import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassMean

/-!
# WX-02. Allow the selected label and the list length to change

Only the ideal-class characters over one field form a finite type.
The family of admissible labels may be infinite. A successful reading
can be a complex linear combination with total absolute weight at most
one. Both the contributing rows and their weights may change.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter TheEndOfRH
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {H : StripLFamily}
    {α : Type} {l : Filter α} {read : Row H → α → ℂ}

def Detected (K : Type) [Field K] [NumberField K] (l : Filter α)
    (read : Row H → α → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in l, ∃ r : Row H, Approx K r.coeff ∧ ε ≤ ‖read r t‖

def Combined (K : Type) [Field K] [NumberField K] (l : Filter α)
    (read : Row H → α → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in l, ∃ (m : ℕ) (rows : Fin m → Row H) (w : Fin m → ℂ),
    (∀ i, Approx K (rows i).coeff) ∧ (∑ i, ‖w i‖) ≤ 1 ∧
      ε ≤ ‖∑ i, w i * read (rows i) t‖

theorem large_entry {m : ℕ} {w v : Fin m → ℂ} {ε : ℝ} (he : 0 < ε)
    (hw : (∑ i, ‖w i‖) ≤ 1) (hv : ε ≤ ‖∑ i, w i * v i‖) :
    ∃ i, ε / 2 ≤ ‖v i‖ := by
  by_contra! h
  have hb : ε ≤ ε / 2 := calc
    ε ≤ ‖∑ i, w i * v i‖ := hv
    _ ≤ ∑ i, ‖w i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖w i‖ * (ε / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h i).le (norm_nonneg _)
    _ = (∑ i, ‖w i‖) * (ε / 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hw (half_pos he).le
    _ = ε / 2 := one_mul _
  exact (half_lt_self he).not_ge hb

theorem combined_iff : Combined K l read ↔ Detected K l read := by
  constructor
  · rintro ⟨ε, he, h⟩
    refine ⟨ε / 2, half_pos he, h.mono ?_⟩
    rintro t ⟨m, rows, w, ha, hw, hv⟩
    obtain ⟨i, hi⟩ := large_entry (v := fun i => read (rows i) t) he hw hv
    exact ⟨rows i, ha i, hi⟩
  · rintro ⟨ε, he, h⟩
    refine ⟨ε, he, h.mono ?_⟩
    rintro t ⟨r, hr, ht⟩
    exact ⟨1, fun _ => r, fun _ => 1, fun _ => hr, by simp, by simpa using ht⟩

/-- All rows with a given character have exactly the same reading on
a common tail. Pigeonhole on characters, then take any actual row
from the recurring character. -/
theorem detected_iff [NeBot l] (model : ClassCharacter K → α → ℂ)
    (heq : ∀ᶠ t in l, ∀ (r : Row H) (χ : ClassCharacter K),
      Same r.coeff (coefficient χ) → read r t = model χ t)
    (ht : ∀ χ, Tendsto (model χ) l (𝓝 (mainTerm χ))) :
    Detected K l read ↔ ∃ r : Row H, Member K r.coeff ∧ Pass K r.coeff := by
  letI : Finite (ClassCharacter K) := finite_characters K
  constructor
  · rintro ⟨ε, he, h⟩
    have hc : ∃ᶠ t in l, ∃ χ : ClassCharacter K,
        ε ≤ ‖model χ t‖ ∧ ∃ r : Row H, Same r.coeff (coefficient χ) := by
      refine (h.and_eventually heq).mono ?_
      rintro t ⟨⟨r, ha, hv⟩, heq'⟩
      obtain ⟨χ, hχ⟩ := (approx_iff_member K _).mp ha
      rw [heq' r χ hχ] at hv
      exact ⟨χ, hv, r, hχ⟩
    obtain ⟨χ, hχ⟩ := frequently_exists.mp hc
    have hl : ε ≤ ‖mainTerm χ‖ :=
      le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (ht χ).norm
        (hχ.mono fun _ hr => hr.1)
    have h1 := (mainTerm_ne_zero_iff χ).mp (norm_pos_iff.mp (he.trans_le hl))
    obtain ⟨_, _, r, hr⟩ := hχ.exists
    exact ⟨r, ⟨χ, hr⟩, (pass_iff hr).mpr h1⟩
  · rintro ⟨r, ⟨χ, hχ⟩, hp⟩
    have hn := (mainTerm_ne_zero_iff χ).mpr ((pass_iff hχ).mp hp)
    have he := norm_pos_iff.mpr hn
    refine ⟨‖mainTerm χ‖ / 2, half_pos he, ?_⟩
    have hb := (ht χ).norm.eventually_const_lt (half_lt_self he)
    refine ((heq.and hb).mono ?_).frequently
    intro t h
    refine ⟨r, (approx_iff_member K _).mpr ⟨χ, hχ⟩, ?_⟩
    rw [h.1 r χ hχ]
    exact h.2.le

def Means (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    Combined K atTop (fun r : Row H => mean r.coeff)

def Residues (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    Combined K (𝓝[>] 1) (fun r : Row H => scaled r.standard)

theorem mean_test (K : Type) [Field K] [NumberField K] (H : StripLFamily) :
    Combined K atTop (fun r : Row H => mean r.coeff) ↔
      ∃ r : Row H, Member K r.coeff ∧ Pass K r.coeff := by
  rw [combined_iff]
  exact detected_iff (fun χ : ClassCharacter K => mean (coefficient χ))
    (Eventually.of_forall fun N _ _ ha => ha.mean_eq N) mean_tendsto

theorem residue_test (K : Type) [Field K] [NumberField K] (H : StripLFamily) :
    Combined K (𝓝[>] 1) (fun r : Row H => scaled r.standard) ↔
      ∃ r : Row H, Member K r.coeff ∧ Pass K r.coeff := by
  rw [combined_iff]
  refine detected_iff (fun χ : ClassCharacter K => scaled (series χ)) ?_ scaled_tendsto
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact fun r _ hc => r.scaled_eq hc hx

theorem means_iff (H : StripLFamily) : Means H ↔ Supply H :=
  ⟨fun h K f nf hK => (mean_test K H).mp (h K hK),
    fun h K f nf hK => (mean_test K H).mpr (h K hK)⟩

theorem residues_iff (H : StripLFamily) : Residues H ↔ Supply H :=
  ⟨fun h K f nf hK => (residue_test K H).mp (h K hK),
    fun h K f nf hK => (residue_test K H).mpr (h K hK)⟩

theorem means_iff_residues (H : StripLFamily) : Means H ↔ Residues H :=
  (means_iff H).trans (residues_iff H).symm

#print axioms large_entry
#print axioms combined_iff
#print axioms detected_iff
#print axioms mean_test
#print axioms residue_test
#print axioms means_iff
#print axioms residues_iff
#print axioms means_iff_residues

end Secondgen.Admission.OddURH.WX02.ClassTest

end
