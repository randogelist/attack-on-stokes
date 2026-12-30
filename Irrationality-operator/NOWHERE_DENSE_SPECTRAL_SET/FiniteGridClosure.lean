import NOWHERE_DENSE_SPECTRAL_SET.LiteratureScreen
import NOWHERE_DENSE_SPECTRAL_SET.NativePreassembly
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite spectral grid route. The KM lift is a consequence of
Kolountzakis--Matolcsi, Tiles with no spectra, Theorem 4.2,
https://arxiv.org/abs/math/0406127.
The antitone varying-domain limit statement is the indexed paper
extension of Greenfeld--Lev Lemma 3.1, not a quoted theorem in
that exact generality. Both inputs remain explicit.
The actual box geometry and arithmetic volume identity are native. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set MeasureTheory Filter Complex
open scoped ENNReal BigOperators Topology

abbrev GridIndex (d : ℕ) := Fin d → ℕ

def gridLo {d : ℕ} (q : ℕ) (a : GridIndex d) : X d :=
  fun i => (a i : ℝ) / q

def gridHi {d : ℕ} (q : ℕ) (a : GridIndex d) : X d :=
  fun i => ((a i : ℝ)+1) / q

def gridHalfCell {d : ℕ} (q : ℕ) (a : GridIndex d) : Set (X d) :=
  Set.pi Set.univ (fun i => Ico (gridLo q a i) (gridHi q a i))

def gridClosedCell {d : ℕ} (q : ℕ) (a : GridIndex d) : Set (X d) :=
  Icc (gridLo q a) (gridHi q a)

def gridHalfDomain {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) : Set (X d) :=
  ⋃ a ∈ A, gridHalfCell q a

def gridClosedDomain {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) : Set (X d) :=
  ⋃ a ∈ A, gridClosedCell q a

theorem NDS_gridHalfCell_measurable {d : ℕ} (q : ℕ) (a : GridIndex d) :
    MeasurableSet (gridHalfCell q a) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

theorem NDS_gridClosedDomain_compact {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) :
    IsCompact (gridClosedDomain q A) :=
  A.isCompact_biUnion (fun _ _ => isCompact_Icc)

theorem NDS_gridHalfCell_disjoint {d : ℕ} (q : ℕ) (hq : 0 < q)
    {a b : GridIndex d} (hab : a ≠ b) :
    Disjoint (gridHalfCell q a) (gridHalfCell q b) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  apply Set.disjoint_left.mpr
  intro x hx hy
  have ha := hx i (mem_univ i)
  have hb := hy i (mem_univ i)
  change (a i : ℝ)/q ≤ x i ∧ x i < ((a i : ℝ)+1)/q at ha
  change (b i : ℝ)/q ≤ x i ∧ x i < ((b i : ℝ)+1)/q at hb
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hstep : (a i : ℝ)+1 ≤ (b i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    exact (not_lt_of_ge (((div_le_div_iff_of_pos_right hqr).mpr hstep).trans hb.1)) ha.2
  · have hstep : (b i : ℝ)+1 ≤ (a i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    exact (not_lt_of_ge (((div_le_div_iff_of_pos_right hqr).mpr hstep).trans ha.1)) hb.2

theorem NDS_gridHalfCell_volume {d : ℕ} (q : ℕ) (a : GridIndex d) :
    volume (gridHalfCell q a) = (ENNReal.ofReal ((q : ℝ)⁻¹))^d := by
  rw [gridHalfCell,Real.volume_pi_Ico]
  have hdiff : ∀ i, gridHi q a i-gridLo q a i = (q : ℝ)⁻¹ := by
    intro i
    unfold gridHi gridLo
    ring
  simp [hdiff]

theorem NDS_gridCell_ae {d : ℕ} (q : ℕ) (a : GridIndex d) :
    gridHalfCell q a =ᵐ[(volume : Measure (X d))] gridClosedCell q a := by
  exact Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
    (f := gridLo q a) (g := gridHi q a)

theorem NDS_gridDomain_ae {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) :
    gridHalfDomain q A =ᵐ[(volume : Measure (X d))] gridClosedDomain q A := by
  classical
  have h : ∀ᵐ x ∂(volume : Measure (X d)),
      ∀ a : GridIndex d, x ∈ gridHalfCell q a ↔ x ∈ gridClosedCell q a := by
    rw [ae_all_iff]
    intro a
    exact (NDS_gridCell_ae q a).mono (fun x hx => Iff.of_eq hx)
  filter_upwards [h] with x hx
  apply propext
  change x ∈ gridHalfDomain q A ↔ x ∈ gridClosedDomain q A
  simp only [gridHalfDomain,gridClosedDomain,Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨a,ha,hm⟩
    exact ⟨a,ha,(hx a).mp hm⟩
  · rintro ⟨a,ha,hm⟩
    exact ⟨a,ha,(hx a).mpr hm⟩

/-- Exact positive-volume arithmetic: each grid site contributes q^(-d). -/
theorem NDS_gridClosedDomain_volume {d : ℕ} (q : ℕ) (hq : 0 < q)
    (A : Finset (GridIndex d)) :
    volume (gridClosedDomain q A) =
      (A.card : ℝ≥0∞) * (ENNReal.ofReal ((q : ℝ)⁻¹))^d := by
  rw [← measure_congr (NDS_gridDomain_ae q A),gridHalfDomain]
  rw [measure_biUnion_finset (fun a _ b _ hab => NDS_gridHalfCell_disjoint q hq hab)
    (fun a _ => NDS_gridHalfCell_measurable q a)]
  simp [NDS_gridHalfCell_volume,nsmul_eq_mul]

/-- The actual finite Fourier zero test with equal cardinalities. -/
def gridPair {d : ℕ} (q : ℕ) (A L : Finset (GridIndex d)) : Prop :=
  0 < q ∧ (∀ a ∈ A, ∀ i, a i < q) ∧ (∀ l ∈ L, ∀ i, l i < q) ∧
  0 < A.card ∧ A.card = L.card ∧
  ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' →
    (∑ a ∈ A, exponentialCharacter
      (fun i => ((l i : ℝ)-(l' i : ℝ))/q) (fun i => (a i : ℝ))) = 0

/-- Scaled closed-grid specialization of KM Theorem 4.2, via finite
characters, affine scaling and equality modulo null boundaries. -/
def CX_KM_gridLift : Prop :=
  ∀ (d q : ℕ) (A L : Finset (GridIndex d)), gridPair q A L →
    isSpectral (gridClosedDomain q A)

/-- Indexed varying-kernel extension of GL Corollary 3.2.
This remains an explicit paper-derived statement, not an admission. -/
def GL_antitoneSpectralLimit : Prop :=
  ∀ (d : ℕ) (A : ℕ → Set (X d)), Antitone A →
    (∀ n, IsCompact (A n)) → 0 < volume (⋂ n, A n) →
    (∀ n, isSpectral (A n)) → isSpectral (⋂ n, A n)

/-- Noncanonical finite tower. No local Hadamard product assumption,
no common spectrum assumption and no measure-law hypotheses. -/
structure SpectralGridTower (d : ℕ) where
  q : ℕ → ℕ
  A : ℕ → Finset (GridIndex d)
  L : ℕ → Finset (GridIndex d)
  pair : ∀ n, gridPair (q n) (A n) (L n)
  nested : Antitone (fun n => gridClosedDomain (q n) (A n))
  mass : ∃ c : ℝ≥0∞, 0 < c ∧
    ∀ n, c ≤ ((A n).card : ℝ≥0∞) * (ENNReal.ofReal ((q n : ℝ)⁻¹))^d
  holes : ∀ U : Set (X d), IsOpen U → U.Nonempty →
    ∃ n, ¬ U ⊆ gridClosedDomain (q n) (A n)

def SpectralGridTower.limit {d : ℕ} (T : SpectralGridTower d) : Set (X d) :=
  ⋂ n, gridClosedDomain (T.q n) (T.A n)

theorem NDS_gridTower_admissible {d : ℕ} (T : SpectralGridTower d) :
    Bornology.IsBounded T.limit ∧ MeasurableSet T.limit ∧
      IsNowhereDense T.limit ∧ 0 < volume T.limit := by
  have hc : ∀ n, IsCompact (gridClosedDomain (T.q n) (T.A n)) :=
    fun n => NDS_gridClosedDomain_compact _ _
  have hm : ∀ n, MeasurableSet (gridClosedDomain (T.q n) (T.A n)) :=
    fun n => (hc n).isClosed.measurableSet
  have hclosed : IsClosed T.limit := isClosed_iInter (fun n => (hc n).isClosed)
  have hnd : IsNowhereDense T.limit := by
    rw [IsNowhereDense,hclosed.closure_eq]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := T.holes _ isOpen_interior ⟨x,hx⟩
    exact hn (interior_subset.trans (iInter_subset _ n))
  obtain ⟨c,hc0,hcMass⟩ := T.mass
  have hmass : ∀ n, c ≤ volume (gridClosedDomain (T.q n) (T.A n)) := by
    intro n
    rw [NDS_gridClosedDomain_volume _ (T.pair n).1]
    exact hcMass n
  have hf : volume (gridClosedDomain (T.q 0) (T.A 0)) ≠ ⊤ :=
    (hc 0).measure_lt_top.ne
  exact ⟨(hc 0).isBounded.subset (iInter_subset _ 0),MeasurableSet.iInter hm,hnd,
    hc0.trans_le (NDS_fusion_iInter_mass volume _ T.nested hm hf c hmass)⟩

/-- Native finite-grid reduction. The open input is the actual tower;
the varying-domain literature extension remains explicit. -/
theorem NDS_remote_from_gridTower {d : ℕ} (hd : 2 ≤ d)
    (KM : CX_KM_gridLift) (Glim : GL_antitoneSpectralLimit)
    (T : SpectralGridTower d) : RemoteEndpoint := by
  obtain ⟨hb,hm,hn,hp⟩ := NDS_gridTower_admissible T
  have hs : isSpectral T.limit := Glim d _ T.nested
    (fun n => NDS_gridClosedDomain_compact _ _) hp
    (fun n => KM d (T.q n) (T.A n) (T.L n) (T.pair n))
  exact ⟨d,hd,T.limit,hb,hm,hn,hp,hs⟩

#print axioms NDS_gridHalfCell_disjoint
#print axioms NDS_gridDomain_ae
#print axioms NDS_gridClosedDomain_volume
#print axioms NDS_gridTower_admissible
#print axioms NDS_remote_from_gridTower

end NowhereDenseSpectralNative
