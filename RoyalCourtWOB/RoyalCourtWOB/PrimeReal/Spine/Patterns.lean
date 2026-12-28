import RoyalCourtWOB.PrimeReal.Spine.RootSeries
import RoyalCourtWOB.PrimeReal.Spine.Trace

/-! A root layout separates the arithmetic placement of the three
increasing sequences from the actual construction of a support. -/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section
open scoped Classical

structure Layout where
  filler : ℕ → ℕ
  free : ℕ → ℕ
  marker : ℕ → ℕ
  reserve : ReserveIndices filler
  free_mono : StrictMono free
  marker_mono : StrictMono marker
  free_root : ∀ i, Root (free i) ∧ 2^50 < free i
  marker_root : ∀ i, Root (marker i) ∧ 2^50 < marker i
  distinct : ∀ i j, free i ≠ marker j
  free_away : ∀ i j, free i ≠ filler j
  marker_away : ∀ i j, marker i ≠ filler j

def finiteStart (E : Set ℕ) (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m+1), term E r

namespace Layout

variable (p : Layout)

def prescribed (A : Set ℕ) : Set ℕ := p.free '' A ∪ p.marker '' A

def w (i : ℕ) : ℝ := (weight (p.filler i) : ℝ)

theorem precise (n : ℕ) : ∃ m : ℕ, 0 < m ∧ (tailCap m : ℝ) ≤ p.w n / 4 := by
  have hw : 0 < weight (p.filler n) :=
    weight_pos (le_trans (by decide : 2 ≤ 2^20) (p.reserve.roots n).1.le)
  obtain ⟨N,hN⟩ := BX31_cap_small (ε := weight (p.filler n) / 4) (by positivity)
  refine ⟨N+1, Nat.succ_pos _, ?_⟩
  unfold w
  exact_mod_cast (hN (N+1) (Nat.le_succ N)).le

def cutoff (n : ℕ) := Nat.find (p.precise n)

def estimate (A : Set ℕ) (n : ℕ) : ℝ :=
  1/2 - finiteStart (p.prescribed A) (p.cutoff n)

theorem estimate_spec (A : Set ℕ) (n : ℕ) :
    1/2 - mass (p.prescribed A) ≤ p.estimate A n ∧
    p.estimate A n ≤ 1/2 - mass (p.prescribed A) + p.w n / 4 := by
  have hm : 0 < p.cutoff n ∧ (tailCap (p.cutoff n) : ℝ) ≤ p.w n / 4 :=
    Nat.find_spec (p.precise n)
  obtain ⟨hl,hu⟩ := mass_remainder (p.prescribed A) hm.1
  unfold estimate finiteStart
  constructor <;> linarith only [hl,hu,hm.2]

theorem image_congr {f : ℕ → ℕ} (hf : StrictMono f) {A B : Set ℕ} {m r : ℕ}
    (h : ∀ i < m, i ∈ A ↔ i ∈ B) (hr : r < m) :
    r ∈ f '' A ↔ r ∈ f '' B := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,(h i (lt_of_le_of_lt (hf.id_le i) hr)).mp hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,(h i (lt_of_le_of_lt (hf.id_le i) hr)).mpr hi,rfl⟩

theorem prescribed_congr {A B : Set ℕ} {m r : ℕ}
    (h : ∀ i < m, i ∈ A ↔ i ∈ B) (hr : r < m) :
    r ∈ p.prescribed A ↔ r ∈ p.prescribed B :=
  or_congr (image_congr p.free_mono h hr) (image_congr p.marker_mono h hr)

theorem estimate_finite (n : ℕ) : ∃ m : ℕ, ∀ A B : Set ℕ,
    (∀ i < m, i ∈ A ↔ i ∈ B) → p.estimate A n = p.estimate B n := by
  refine ⟨p.cutoff n + 1, ?_⟩
  intro A B h
  unfold estimate finiteStart
  apply congrArg (fun y : ℝ => 1/2 - y)
  refine Finset.sum_congr rfl ?_
  intro r hr
  simp only [term,p.prescribed_congr h (Finset.mem_range.mp hr)]

def support (A : Set ℕ) : Set ℕ :=
  p.prescribed A ∪ p.filler '' fill p.w (p.estimate A)

theorem support_finite (N : ℕ) : ∃ m : ℕ, ∀ A B : Set ℕ,
    (∀ i < m, i ∈ A ↔ i ∈ B) → ∀ r < N, r ∈ p.support A ↔ r ∈ p.support B := by
  obtain ⟨k,hk⟩ := BX33_finite p.w p.estimate p.estimate_finite N
  refine ⟨max N k, ?_⟩
  intro A B h r hr
  have hN := fun i (hi : i < N) => h i (lt_of_lt_of_le hi (le_max_left N k))
  have he := hk A B (fun i hi => h i (lt_of_lt_of_le hi (le_max_right N k)))
  exact or_congr (p.prescribed_congr hN hr) (image_congr p.reserve.increasing he hr)

theorem free_bits (A : Set ℕ) (n : ℕ) : p.free n ∈ p.support A ↔ n ∈ A := by
  constructor
  · rintro ((⟨i,hi,h⟩ | ⟨j,_,h⟩) | ⟨k,_,h⟩)
    · exact p.free_mono.injective h ▸ hi
    · exact (p.distinct n j h.symm).elim
    · exact (p.free_away n k h.symm).elim
  · exact fun hn => Or.inl (Or.inl ⟨n,hn,rfl⟩)

theorem marker_bits (A : Set ℕ) (n : ℕ) : p.marker n ∈ p.support A ↔ n ∈ A := by
  constructor
  · rintro ((⟨i,_,h⟩ | ⟨j,hj,h⟩) | ⟨k,_,h⟩)
    · exact (p.distinct i n h).elim
    · exact p.marker_mono.injective h ▸ hj
    · exact (p.marker_away n k h.symm).elim
  · exact fun hn => Or.inl (Or.inr ⟨n,hn,rfl⟩)

theorem marker_value (A : Set ℕ) :
    mass (p.support A ∩ Set.range p.marker) = z (weight ∘ p.marker) A := by
  have h : p.support A ∩ Set.range p.marker = p.marker '' A := by
    ext x
    constructor
    · rintro ⟨hx,⟨n,rfl⟩⟩
      exact ⟨n,(p.marker_bits A n).mp hx,rfl⟩
    · rintro ⟨n,hn,rfl⟩
      exact ⟨(p.marker_bits A n).mpr hn,⟨n,rfl⟩⟩
  rw [h, mass_code p.marker_mono.injective]

theorem half (A : Set ℕ) : mass (p.support A) = 1/2 := by
  have hs : ∀ r ∈ p.prescribed A, 2^50 < r := by
    rintro r (⟨n,_,rfl⟩ | ⟨n,_,rfl⟩)
    · exact (p.free_root n).2
    · exact (p.marker_root n).2
  have hd : Disjoint (p.prescribed A) (p.filler '' fill p.w (p.estimate A)) := by
    rw [Set.disjoint_left]
    rintro _ (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) ⟨j,_,he⟩
    · exact p.free_away i j he.symm
    · exact p.marker_away i j he.symm
  obtain ⟨hl,hu⟩ := mass_small hs
  obtain ⟨hw,hc⟩ := p.reserve.filling
  rw [support,mass_union hd,mass_image p.reserve.increasing.injective]
  exact BX33 hw hc hl hu (p.estimate A) (p.estimate_spec A)

theorem roots (A : Set ℕ) : ∀ r ∈ p.support A, Root r := by
  rintro r ((⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩)
  · exact (p.free_root i).1
  · exact (p.marker_root i).1
  · exact p.reserve.roots i

theorem injective : Function.Injective p.support := by
  intro A B h
  ext i
  rw [← p.free_bits A i, ← p.free_bits B i, h]

end Layout

theorem BX33_prime (p : Layout) (A : Set ℕ) :
    (∀ r ∈ p.support A, Root r) ∧ mass (p.support A) = 1/2 ∧
    (∀ n, p.free n ∈ p.support A ↔ n ∈ A) ∧
    (∀ n, p.marker n ∈ p.support A ↔ n ∈ A) ∧
    mass (p.support A ∩ Set.range p.marker) = z (weight ∘ p.marker) A :=
  ⟨p.roots A,p.half A,p.free_bits A,p.marker_bits A,p.marker_value A⟩

end
end RoyalCourtWOB.PrimeReal
