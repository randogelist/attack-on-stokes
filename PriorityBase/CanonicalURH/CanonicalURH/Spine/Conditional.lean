import CanonicalURH.Spine.Gap
import CanonicalURH.Spine.Langlands

/-! Conditional routes to the frozen target. Every theorem quantifies over
an explicit registry. No implicit default family or registry is installed. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH.Registry
open Filter

variable {D : Type*} (R : Registry D)

/-- Testing the full union needs no comparison between sectors. -/
theorem canonical_all_energy (t : ℕ) :
    URH.Canonical R ↔ URH.Total R ∧ URH.Herglotz.energy R.allMarks t = 0 :=
  and_congr Iff.rfl (R.arithmetic_iff.trans (line_iff_energy_zero R.allMarks t))

/-- The remaining motive marks stay visible in the absence of products. -/
theorem residual_energy (s : R.Inputs) (c : R.ClassicalTotal) (t : ℕ) :
    URH.Canonical R ↔ R.MotiveTotal ∧ URH.Herglotz.energy (R.zeros .cusp) t = 0 ∧
      URH.Line (R.zeros .motive \ R.zeros .cusp) :=
  (R.complete_split s c).trans (and_congr Iff.rfl
    (and_congr (line_iff_energy_zero (R.zeros .cusp) t) Iff.rfl))

theorem local_cusp_iff (p : R.ClassicalData) (c : R.ClassicalTotal)
    (products : R.LocalProducts) :
    URH.Canonical R ↔ URH.Line (R.zeros .cusp) := by
  obtain ⟨a,b⟩ := R.local_iff (R.classical_inputs p) c p.regular products
  exact a.trans b

theorem cusp_projection (c : R.ClassicalTotal) (laws : R.CuspLaws) :
    ∀ z ∈ R.zeros .cusp, (z.re : ℂ) ∈ R.zeros .cusp :=
  fun _ hz => R.translated c laws hz rfl

/-- Without twist laws, one exact zero or cofinally many strict upper
bounds both suffice. -/
theorem local_energy_iff (p : R.ClassicalData) (c : R.ClassicalTotal)
    (products : R.LocalProducts) (t : ℕ) :
    (URH.Canonical R ↔ URH.Herglotz.energy (R.zeros .cusp) t = 0) ∧
    (URH.Canonical R ↔ ∀ m : ℕ, ∃ u : ℕ, m ≤ u ∧
      URH.Herglotz.energy (R.zeros .cusp) u < 1) := by
  have h := R.local_cusp_iff p c products
  exact ⟨h.trans (line_iff_energy_zero _ t), h.trans (line_iff_cofinal_gap _)⟩

/-- A single strict upper bound suffices with the projection law. -/
theorem local_gap_iff (p : R.ClassicalData) (c : R.ClassicalTotal)
    (laws : R.CuspLaws) (products : R.LocalProducts) (t : ℕ) :
    URH.Canonical R ↔ URH.Herglotz.energy (R.zeros .cusp) t < 1 :=
  (R.local_cusp_iff p c products).trans (line_iff_energy_gap (R.cusp_projection c laws) t)

/-- Realization alone supplies all analytic completions. -/
theorem realized_total {A : LiftData D} (r : URH.Langlands.Realization R A) :
    URH.Total R := by
  apply (URH.total_iff R).mpr
  intro d
  obtain ⟨j,_,_,hj,_⟩ := r d
  exact ⟨j,hj⟩

/-- The germ products in Realization imply actual coverage of every
positive strip order. No regularity of the factors is needed for an
unsigned product, even if some of the orders are negative. -/
theorem realized_marks {A : LiftData D} (r : URH.Langlands.Realization R A) :
    R.allMarks = R.zeros .cusp := by
  have ht := (URH.total_iff R).mp (R.realized_total r)
  apply Set.Subset.antisymm
  · rintro z ⟨j,hz⟩
    obtain ⟨_,n,p,_,_,_,_,hp,_,b,hb⟩ := r j.val.1
    have hc (i : Fin n) : ∃ k : R.Completed, R.descriptor k = p i := ht (p i)
    choose k hk using hc
    have matchRight (i : Fin n) : ∀ᶠ a : ℝ in atTop,
        ∀ s : ℂ, a < s.re → (k i).val.2 s = R.germ (p i) s := by
      obtain ⟨a,ha⟩ := (k i).property.1.2.2
      have hki : (k i).val.1 = p i := hk i
      filter_upwards [eventually_ge_atTop a] with u hu
      intro s hs
      rw [ha s (hu.trans_lt hs), hki]
    obtain ⟨a,ha⟩ := (Filter.eventually_all.mpr matchRight).exists
    obtain ⟨d,hd⟩ := j.property.1.2.2
    have eq : ∀ s : ℂ, max d (max b a) < s.re →
        j.val.2 s = (∏ i : Fin n, ((k i).val.2) ^ (1 : ℤ)) s := by
      intro s hs
      obtain ⟨hsd,hsba⟩ := max_lt_iff.mp hs
      obtain ⟨hsb,hsa⟩ := max_lt_iff.mp hsba
      rw [hd s hsd, hb s hsb]
      simp only [zpow_one, Finset.prod_apply]
      exact Finset.prod_congr rfl fun i _ => (ha i s hsa).symm
    have hpos : 0 < R.row j z := hz
    rw [R.signed_row j k (fun _ => 1) eq z] at hpos
    by_contra hn
    apply hpos.not_ge
    apply Finset.sum_nonpos
    intro i _
    rw [one_mul]
    exact le_of_not_gt fun h => hn ((R.zero_iff .cusp z).mpr ⟨k i, by rw [hk i]; exact hp i, h⟩)
  · intro z hz
    obtain ⟨j,_,hj⟩ := (R.zero_iff .cusp z).mp hz
    exact ⟨j,hj⟩

/-- This route does not use URH.Langlands.Statement, whose first
conjunct already contains the arithmetic line law. -/
theorem realized_cusp_iff {A : LiftData D} (r : URH.Langlands.Realization R A) :
    URH.Canonical R ↔ URH.Line (R.zeros .cusp) := by
  change URH.Total R ∧ R.Arithmetic ↔ Line (R.zeros .cusp)
  rw [and_iff_right (R.realized_total r), R.arithmetic_iff, R.realized_marks r]

theorem realized_gap_iff {A : LiftData D} (r : URH.Langlands.Realization R A)
    (laws : R.CuspLaws) (t : ℕ) :
    URH.Canonical R ↔ URH.Herglotz.energy (R.zeros .cusp) t < 1 := by
  have c : R.ClassicalTotal := fun d _ => R.realized_total r d
  exact (R.realized_cusp_iff r).trans (line_iff_energy_gap (R.cusp_projection c laws) t)

end CanonicalURH.Registry
end
