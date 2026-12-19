import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindGrid
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# WX-02 / WX-I02. Rectangular grids for the literal cover

All grid vertices are explicit. The equivalences use the literal carrier
and an arbitrary target strip family. The final applications fix the
selected family. Their remaining supplier is the finite grid test itself.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Classical Topology

namespace Grid

def coordinate (a b : ℝ) (n i : ℕ) : ℝ := a + (i : ℝ) * (b - a) / (n : ℝ)

private theorem coordinate_mem {a b : ℝ} (hab : a < b) {n i : ℕ} (hn : 0 < n)
    (hi : i ≤ n) : coordinate a b n i ∈ Set.Icc a b := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hba := sub_pos.mpr hab
  have ht : (i : ℝ) * (b - a) / (n : ℝ) ≤ b - a := by
    rw [div_le_iff₀ hp, mul_comm (b - a)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hba.le
  exact ⟨le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (Nat.cast_nonneg i) hba.le) hp.le), by unfold coordinate; linarith⟩

private def lowerIndex (a b x : ℝ) (n : ℕ) : ℕ := ⌊(x - a) * (n : ℝ) / (b - a)⌋₊

/-- Rounding down includes the last vertex when x is the right endpoint. -/
private theorem lowerIndex_spec {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    {n : ℕ} (hn : 0 < n) :
    lowerIndex a b x n ≤ n ∧
    |coordinate a b n (lowerIndex a b x n) - x| ≤ (b - a) / (n : ℝ) := by
  let t := (x - a) * (n : ℝ) / (b - a)
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hba := sub_pos.mpr hab
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hp.le) hba.le
  have htop : t ≤ (n : ℝ) := by
    unfold t
    rw [div_le_iff₀ hba, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) hp.le
  refine ⟨Nat.floor_le_of_le htop, ?_⟩
  have he : coordinate a b n (lowerIndex a b x n) - x =
      ((⌊t⌋₊ : ℝ) - t) * (b - a) / (n : ℝ) := by
    change a + (⌊t⌋₊ : ℝ) * (b - a) / (n : ℝ) - x = _
    have ht' : t * (b - a) = (x - a) * (n : ℝ) := div_mul_cancel₀ _ hba.ne'
    rw [sub_mul, ht']
    field_simp <;> ring
  rw [he, abs_div, abs_mul, abs_of_pos hba, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  exact (mul_le_mul_of_nonneg_right (Nat.abs_floor_sub_le ht) hba.le).trans (one_mul _).le

def vertex (a b c d : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℂ :=
  ⟨coordinate a b n p.1, coordinate c d n p.2⟩

def vertices (a b c d : ℝ) (n : ℕ) : Finset ℂ :=
  ((Finset.range (n + 1)).product (Finset.range (n + 1))).image (vertex a b c d n)

/-- Both axes have n equal subdivisions. The sum of the side lengths
is an upper bound for n times the distance to a chosen vertex. -/
def rectangle {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Mesh (Set.Icc a b ×ℂ Set.Icc c d) where
  nodes := vertices a b c d
  inside := by
    intro n hn z hz
    unfold vertices at hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    exact ⟨coordinate_mem hab hn (Finset.mem_range_succ_iff.mp hi),
      coordinate_mem hcd hn (Finset.mem_range_succ_iff.mp hj)⟩
  nearby := by
    intro z hz
    change z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d at hz
    let p := fun n => (lowerIndex a b z.re n, lowerIndex c d z.im n)
    refine ⟨fun n => vertex a b c d n (p n), (b - a) + (d - c), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hi, hx⟩ := lowerIndex_spec hab hz.1 hn
    obtain ⟨hj, hy⟩ := lowerIndex_spec hcd hz.2 hn
    refine ⟨Finset.mem_image.mpr ⟨p n, Finset.mk_mem_product
      (Finset.mem_range_succ_iff.mpr hi) (Finset.mem_range_succ_iff.mpr hj), rfl⟩, ?_⟩
    change dist (vertex a b c d n (p n)) z ≤ ((b - a) + (d - c)) / (n : ℝ)
    rw [dist_eq_norm, add_div]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hx hy)

def box (k : ℕ) : Set ℂ :=
  Set.Icc (1 / (k : ℝ)) (1 - 1 / (k : ℝ)) ×ℂ Set.Icc (-(k : ℝ)) (k : ℝ)

theorem compact_box (k : ℕ) : IsCompact (box k) := isCompact_Icc.reProdIm isCompact_Icc

def boxMesh (k : ℕ) (hk : 3 ≤ k) : Mesh (box k) := by
  have h : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k : ℝ) := by linarith
  have hq : 1 / (k : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h
  exact rectangle (a := 1 / (k : ℝ)) (b := 1 - 1 / (k : ℝ))
    (c := -(k : ℝ)) (d := k) (by linarith) (by linarith)

theorem box_subset {k : ℕ} (hk : 3 ≤ k) : box k ⊆ strip := by
  intro z hz
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hq := one_div_pos.mpr hp
  have hr : z.re ∈ Set.Icc (1 / (k : ℝ)) (1 - 1 / (k : ℝ)) := hz.1
  exact ⟨hq.trans_le hr.1, hr.2.trans_lt (sub_lt_self _ hq)⟩

theorem mem_box {z : ℂ} (hz : InCriticalStrip z) :
    ∃ k : ℕ, 3 ≤ k ∧ z ∈ box k := by
  obtain ⟨k, hk⟩ := exists_nat_gt
    (max (3 : ℝ) (max (1 / z.re) (max (1 / (1 - z.re)) |z.im|)))
  obtain ⟨h3, hrest⟩ := max_lt_iff.mp hk
  obtain ⟨hl, hrest⟩ := max_lt_iff.mp hrest
  obtain ⟨hr, hi⟩ := max_lt_iff.mp hrest
  have hp : 0 < (k : ℝ) := by linarith
  have ha := (one_div_lt hp hz.1).mpr hl
  have hb := (one_div_lt hp (sub_pos.mpr hz.2)).mpr hr
  refine ⟨k, by exact_mod_cast h3.le, ?_⟩
  change z.re ∈ Set.Icc (1 / (k : ℝ)) (1 - 1 / (k : ℝ)) ∧ z.im ∈ Set.Icc (-(k : ℝ)) k
  exact ⟨⟨ha.le, by linarith⟩, abs_le.mp hi.le⟩

end Grid

/-- One finite set per literal function and box, independent of n. -/
def GridMatches (H : StripLFamily) : Prop :=
  ∀ d : LiteralDedekindValue, ∀ k : ℕ, ∀ hk : 3 ≤ k,
    Grid.Frequent d.val H (Grid.boxMesh k hk)

def EventualGridMatches (H : StripLFamily) : Prop :=
  ∀ d : LiteralDedekindValue, ∀ k : ℕ, ∀ hk : 3 ≤ k,
    Grid.Eventual d.val H (Grid.boxMesh k hk)

variable {H : StripLFamily}

theorem eventual_grids_of_cover
    (h : ZeroCover (dedekindMarked literalDedekindFamily) H.marked) :
    EventualGridMatches H := by
  intro d k hk
  have ha : AnalyticOnNhd ℂ d.val Grid.strip :=
    (trivialHeckeSector.holomorphic d).analyticOnNhd Grid.strip_open
  have hn : ∃ z ∈ Grid.strip, d.val z ≠ 0 := trivialHeckeSector.nonzero d
  refine (Grid.uniform_of_cover (H := H) (Grid.compact_box k) (Grid.box_subset hk) ha hn
    ?_).eventual (Grid.boxMesh k hk)
  intro z hz he
  obtain ⟨L, _, hL⟩ := h d z ⟨Grid.box_subset hk hz, he⟩
  exact ⟨L, hL⟩

theorem EventualGridMatches.frequent (h : EventualGridMatches H) : GridMatches H :=
  fun d k hk => (h d k hk).frequent

theorem GridMatches.cover (h : GridMatches H) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked := by
  intro d z hz
  change LiteralDedekindValue at d
  change InCriticalStrip z ∧ d.val z = 0 at hz
  obtain ⟨k, hk, hzk⟩ := Grid.mem_box hz.1
  have hd : DifferentiableAt ℂ d.val z :=
    (trivialHeckeSector.holomorphic d).differentiableAt (Grid.strip_open.mem_nhds hz.1)
  obtain ⟨L, hL⟩ := (h d k hk).witness (Grid.box_subset hk) hzk hd hz.2
  exact ⟨L, hz.1, hL⟩

theorem grid_iff_cover (H : StripLFamily) :
    GridMatches H ↔ ZeroCover (dedekindMarked literalDedekindFamily) H.marked :=
  ⟨GridMatches.cover, fun h => (eventual_grids_of_cover h).frequent⟩

theorem eventual_grid_iff_cover (H : StripLFamily) :
    EventualGridMatches H ↔ ZeroCover (dedekindMarked literalDedekindFamily) H.marked :=
  ⟨fun h => h.frequent.cover, eventual_grids_of_cover⟩

theorem selected_grid_h2 (h : GridMatches selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  h.cover

def selected_grid_providers
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : GridMatches selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies where
  hecke := h1
  dedekind := selected_grid_h2 h
  classField := h3

theorem selected_grid_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : GridMatches selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 (selected_grid_h2 h) h3 h4 h5 h6 h7

#check @selected_grid_h2
#check @selected_grid_providers
#check @selected_grid_root
#print axioms Grid.boxMesh
#print axioms Grid.mem_box
#print axioms grid_iff_cover
#print axioms eventual_grid_iff_cover
#print axioms selected_grid_h2
#print axioms selected_grid_providers
#print axioms selected_grid_root

end Secondgen.Admission.OddURH.WX02

end
