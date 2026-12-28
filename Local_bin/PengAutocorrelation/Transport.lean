import Ramps
import Positive
import Application

/-!
Translate a contiguous support to a finite vector. The correlation
used by the transport calculation counts exactly the same pairs.
-/
noncomputable section
namespace Peng.Cert
open Finset Function

def vec (Z : ℤ → ℝ) (l : ℤ) (i : ℕ) := Z (l+i)
def interval (l : ℤ) (M : ℕ) := (range M).image (fun i : ℕ => l+(i:ℤ))

lemma interval_mem {i l : ℤ} {M : ℕ} : i ∈ interval l M ↔ l ≤ i ∧ i < l+M := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := mem_range.mp hj
    omega
  · intro h
    exact mem_image.mpr ⟨(i-l).toNat,mem_range.mpr (by omega),by omega⟩

lemma vec_mass {Z : ℤ → ℝ} {l : ℤ} {M : ℕ}
    (hs : support Z ⊆ ↑(interval l M)) :
    Ramps.normMass M (vec Z l) = ∑ᶠ i, Z i * Real.sqrt (Z i) := by
  have he : support (fun i => Z i * Real.sqrt (Z i)) ⊆ ↑(interval l M) := by
    intro i hi
    apply hs
    exact fun hz => hi (by simp [hz])
  rw [finsum_eq_sum_of_support_subset _ he, interval, sum_image (by
    intro i _ j _ h; dsimp at h; omega)]
  rfl

lemma vec_corr {Z : ℤ → ℝ} {l : ℤ} {M : ℕ}
    (hs : support Z ⊆ ↑(interval l M)) (n : ℕ) :
    Ramps.corr M (vec Z l) n = autocorr Z n := by
  have he : support (fun i => Z i * Z (i+n)) ⊆ ↑(interval l M) := by
    intro i hi
    apply hs
    exact fun hz => hi (by simp [hz])
  rw [autocorr,finsum_eq_sum_of_support_subset _ he, interval, sum_image (by
    intro i _ j _ h; dsimp at h; omega),Ramps.corr,Ramps.cells,sum_product]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_ite_eq,vec]
  split
  · rw [Nat.cast_add,add_assoc]
  · have hh : Z (l + i + n) = 0 := by
      by_contra hn
      have hh := interval_mem.mp (hs hn)
      rename_i h
      rw [mem_range] at h
      omega
    rw [hh,mul_zero]

lemma positive_prefix (f : ℤ → ℝ) (k : ℕ) :
    (∑ i ∈ Icc 1 (k:ℤ), f i) = ∑ n ∈ range k, f ((n+1:ℕ):ℤ) := by
  have he : Icc 1 (k:ℤ) = (range k).image (fun n : ℕ => ((n+1:ℕ):ℤ)) := by
    ext i
    rw [mem_Icc,mem_image]
    constructor
    · intro h
      exact ⟨(i-1).toNat,mem_range.mpr (by omega),by omega⟩
    · rintro ⟨j,hj,rfl⟩
      have := mem_range.mp hj
      omega
  rw [he,sum_image (by intro i _ j _ h; dsimp at h; omega)]

lemma vec_prefix_le {Z : ℤ → ℝ} {l : ℤ} {M : ℕ}
    (hs : support Z ⊆ ↑(interval l M)) (hn : ∀ i, 0 ≤ Z i) (k : ℕ) :
    (∑ i ∈ Icc 1 (k:ℤ), (autocorr Z i)^3) ≤ ∑ n ∈ range M,
      Ramps.corr M (vec Z l) (n+1)^3 := by
  rw [positive_prefix (fun i => (autocorr Z i)^3)]
  simp only [← vec_corr hs]
  rcases le_total k M with hle|hge
  · apply sum_le_sum_of_subset_of_nonneg (range_mono hle)
    intro i _ _
    rw [vec_corr hs]
    exact pow_nonneg (autocorr_nonneg hn _) 3
  · apply le_of_eq
    symm
    refine sum_subset (range_mono hge) fun i hi hm => ?_
    have hlt : M ≤ i := le_of_not_gt (fun h => hm (mem_range.mpr h))
    have hz : Ramps.corr M (vec Z l) (i+1) = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have hb := mem_range.mp (mem_product.mp hp).2
      exact if_neg (by omega)
    rw [hz]
    norm_num

end Peng.Cert
