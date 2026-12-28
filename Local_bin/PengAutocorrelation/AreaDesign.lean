import Ramps
import Mathlib.Algebra.BigOperators.Field

/-! Build the finite transport design from strip areas. -/
noncomputable section
namespace Peng.Ramps

open Finset
abbrev Pair := ℕ × ℕ
abbrev Entry := (Pair × Pair) × ℕ
abbrev Area := ℕ → Pair → Pair → ℕ → ℝ

def entries (N M : ℕ) := (cells N ×ˢ cells M) ×ˢ range M

def density (M : ℕ) (Z : ℕ → ℝ) (i : ℕ) :=
  Z i * Real.sqrt (Z i) / normMass M Z

def slope (g p : ℕ → ℝ) (j i : ℕ) := g j / p i

structure Correct (N M : ℕ) (g p : ℕ → ℝ) (F : Area) : Prop where
  nn : ∀ k ∈ range (2*N), ∀ j ∈ cells N, ∀ i ∈ cells M, ∀ n ∈ range M,
    0 ≤ F k j i n
  src : ∀ k ∈ range (2*N), ∀ j ∈ cells N,
    (∑ i ∈ cells M, ∑ n ∈ range M, F k j i n) =
      if j.1+j.2 = k ∨ j.1+j.2+1 = k then (1:ℝ)/2 else 0
  tgt : ∀ i ∈ cells M, ∀ n ∈ range M,
    (∑ k ∈ range (2*N), ∑ j ∈ cells N,
      F k j i n * slope g p j.1 i.1 * slope g p j.2 i.2) =
      halfCell i.1 i.2 n + halfCell i.2 i.1 n
  packed : ∀ k ∈ range (2*N), ∀ n ∈ range M,
    (∑ j ∈ cells N, ∑ i ∈ cells M,
      (slope g p j.1 i.1 + slope g p j.2 i.2) * F k j i n) ≤ 2

def blank : Tile := ⟨0,0,0,0,0,0,0,0,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

lemma mass_pos {M : ℕ} (hm : 0 < M) {Z : ℕ → ℝ} (hz : ∀ i < M, 0 < Z i) :
    0 < normMass M Z :=
  sum_pos (fun i hi => mul_pos (hz i (mem_range.mp hi))
    (Real.sqrt_pos.mpr (hz i (mem_range.mp hi)))) (nonempty_range_iff.mpr hm.ne')

lemma density_pos {M : ℕ} (hm : 0 < M) {Z : ℕ → ℝ} (hz : ∀ i < M, 0 < Z i) :
    ∀ i < M, 0 < density M Z i :=
  fun i hi => div_pos (mul_pos (hz i hi) (Real.sqrt_pos.mpr (hz i hi))) (mass_pos hm hz)

lemma density_sum {M : ℕ} (hm : 0 < M) {Z : ℕ → ℝ} (hz : ∀ i < M, 0 < Z i) :
    ∑ i ∈ range M, density M Z i = 1 := by
  unfold density
  rw [← sum_div]
  exact div_self (mass_pos hm hz).ne'

lemma corr_nn {M : ℕ} {Z : ℕ → ℝ} (hz : ∀ i < M, 0 < Z i) (n : ℕ) :
    0 ≤ corr M Z n := by
  refine sum_nonneg fun p hp => ?_
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  split
  · exact mul_nonneg (hz _ (mem_range.mp h₁)).le (hz _ (mem_range.mp h₂)).le
  · exact le_rfl

variable {N M : ℕ} {G Z : ℕ → ℝ} {Q : ℝ} {F : Area}

def buildTile (hm : 0 < M) (hz : ∀ i < M, 0 < Z i)
    (hg : ∀ j < N, 0 < G j / Q)
    (hc : Correct N M (fun j => G j / Q) (density M Z) F) (k : ℕ) (e : Entry) : Tile :=
  if h : k ∈ range (2*N) ∧ e ∈ entries N M then by
    have hk := h.1
    have hh := mem_product.mp h.2
    have hn := hh.2
    have hj := (mem_product.mp hh.1).1
    have hi := (mem_product.mp hh.1).2
    have hj1 := (mem_product.mp hj).1
    have hj2 := (mem_product.mp hj).2
    have hi1 := (mem_product.mp hi).1
    have hi2 := (mem_product.mp hi).2
    let j := e.1.1
    let i := e.1.2
    exact ⟨F k j i e.2, slope (fun r => G r / Q) (density M Z) j.1 i.1,
      slope (fun r => G r / Q) (density M Z) j.2 i.2, G j.1/Q, G j.2/Q, Z i.1, Z i.2,
      corr M Z (e.2+1), hc.nn k hk _ hj _ hi _ hn,
      (div_pos (hg _ (mem_range.mp hj1)) (density_pos hm hz _ (mem_range.mp hi1))).le,
      (div_pos (hg _ (mem_range.mp hj2)) (density_pos hm hz _ (mem_range.mp hi2))).le,
      (hz _ (mem_range.mp hi1)).le,(hz _ (mem_range.mp hi2)).le,corr_nn hz _⟩
  else blank

def makeDesign (hm : 0 < M) (hz : ∀ i < M, 0 < Z i)
    (hg : ∀ j < N, 0 < G j / Q)
    (hc : Correct N M (fun j => G j / Q) (density M Z) F) :
    Design (entries N M) M N Z G Q where
  w := buildTile hm hz hg hc
  src e := e.1.1
  tag e := (e.1.2,e.2)
  hsrc _ he := (mem_product.mp (mem_product.mp he).1).1
  htag _ he := mem_product.mpr ⟨(mem_product.mp (mem_product.mp he).1).2,
    (mem_product.mp he).2⟩
  source k hk e he := by rw [buildTile,dif_pos ⟨hk,he⟩];exact ⟨rfl,rfl⟩
  target k hk e he := by rw [buildTile,dif_pos ⟨hk,he⟩];exact ⟨rfl,rfl,rfl⟩
  carries k hk e he := by
    have hi := (mem_product.mp (mem_product.mp he).1).2
    have h1 := (density_pos hm hz _ (mem_range.mp (mem_product.mp hi).1)).ne'
    have h2 := (density_pos hm hz _ (mem_range.mp (mem_product.mp hi).2)).ne'
    apply carries_of_slopes (mass_pos hm hz)
    · rw [buildTile,dif_pos ⟨hk,he⟩]
      exact (div_mul_cancel₀ _ h1).symm
    · rw [buildTile,dif_pos ⟨hk,he⟩]
      exact (div_mul_cancel₀ _ h2).symm
  sourceAreas k hk p hp := by
    have he : (∑ e ∈ (entries N M).filter (fun e => e.1.1 = p),
        (buildTile hm hz hg hc k e).area) =
        ∑ e ∈ (entries N M).filter (fun e => e.1.1 = p), F k e.1.1 e.1.2 e.2 := by
      refine sum_congr rfl fun e he => ?_
      rw [buildTile,dif_pos ⟨hk,(mem_filter.mp he).1⟩]
    rw [he, sum_filter, entries, sum_product, sum_product]
    simpa only [← ite_sum_zero,sum_ite_eq',hp,if_true] using hc.src k hk p hp
  targetAreas p hp := by
    obtain ⟨hi,hn⟩ := mem_product.mp hp
    rw [← hc.tgt p.1 hi p.2 hn]
    refine sum_congr rfl fun k hk => ?_
    let f := fun e : Entry => F k e.1.1 e.1.2 e.2 *
      slope (fun r => G r / Q) (density M Z) e.1.1.1 e.1.2.1 *
      slope (fun r => G r / Q) (density M Z) e.1.1.2 e.1.2.2
    have he (e : Entry) (he : e ∈ entries N M) :
        mass (buildTile hm hz hg hc k e) = f e := by
      rw [buildTile,dif_pos ⟨hk,he⟩];rfl
    rw [sum_congr rfl (fun e he' => he e (mem_filter.mp he').1),
      sum_filter,entries,sum_product,sum_product]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single_of_mem _ hi]
    · rw [sum_eq_single_of_mem _ hn]
      · simp
      · intro i _ h
        exact if_neg (fun e => h (congrArg Prod.snd e))
    · intro i _ h
      exact sum_eq_zero fun n _ => if_neg (fun e => h (congrArg Prod.fst e))
  packing k hk n hn := by
    let f := fun e : Entry => (slope (fun r => G r / Q) (density M Z) e.1.1.1 e.1.2.1 +
      slope (fun r => G r / Q) (density M Z) e.1.1.2 e.1.2.2) * F k e.1.1 e.1.2 e.2
    have he (e : Entry) (he : e ∈ entries N M) :
        ((buildTile hm hz hg hc k e).slope₁ + (buildTile hm hz hg hc k e).slope₂) *
        (buildTile hm hz hg hc k e).area = f e := by
      rw [buildTile,dif_pos ⟨hk,he⟩]
    rw [sum_congr rfl (fun e he' => he e (mem_filter.mp he').1),
      sum_filter,entries,sum_product,sum_product]
    have hmem := mem_range.mpr hn
    simp only [sum_ite_eq',hmem,if_true]
    exact hc.packed k hk n hmem

end Peng.Ramps
