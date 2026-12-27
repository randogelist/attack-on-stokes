import Mathlib

/-! BX04–BX06. Each row gives the integer order of a completed function
in the strip, extended by zero off the strip. A negative value denotes
a pole. Arithmetic identities and the analytic interpretation of rows
are inputs. The support implications are proved below. -/
set_option autoImplicit false
namespace CanonicalURH

abbrev OrderRow := ℂ → ℤ

def orderZeros (R : Set OrderRow) : Set ℂ := {z | ∃ f ∈ R, 0 < f z}
def orderPoles (R : Set OrderRow) : Set ℂ := {z | ∃ f ∈ R, f z < 0}
def regularRows (R : Set OrderRow) : Prop := ∀ f ∈ R, ∀ z, 0 ≤ f z

theorem orderZeros_mono {R S : Set OrderRow} (h : R ⊆ S) :
    orderZeros R ⊆ orderZeros S := by
  rintro z ⟨f,hf,hz⟩
  exact ⟨f,h hf,hz⟩

/-- A positive signed order needs an actual zero of a numerator factor. -/
theorem signed_positive {n : ℕ} (b a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i)
    (h : 0 < ∑ i, b i * a i) : ∃ i, 0 < b i ∧ 0 < a i := by
  by_contra hn
  apply h.not_ge
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : 0 < a i
  · have hb : b i ≤ 0 := le_of_not_gt fun hp => hn ⟨i,hp,hi⟩
    exact mul_nonpos_of_nonpos_of_nonneg hb (ha i)
  · have he : a i = 0 := le_antisymm (le_of_not_gt hi) (ha i)
    simp [he]

/-- The polar case uses a denominator factor. -/
theorem signed_negative {n : ℕ} (b a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i)
    (h : ∑ i, b i * a i < 0) : ∃ i, b i < 0 ∧ 0 < a i := by
  by_contra hn
  apply h.not_ge
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : 0 < a i
  · have hb : 0 ≤ b i := le_of_not_gt fun hp => hn ⟨i,hp,hi⟩
    exact mul_nonneg hb (ha i)
  · have he : a i = 0 := le_antisymm (le_of_not_gt hi) (ha i)
    simp [he]

theorem unsigned_positive_iff {n : ℕ} (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) :
    0 < ∑ i, a i ↔ ∃ i, 0 < a i := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := signed_positive (fun _ => 1) a ha (by simpa using h)
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact hi.trans_le (Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i))

/-- The same finite decomposition works at every point. -/
def SignedRows (R S : Set OrderRow) : Prop :=
  ∀ r ∈ R, ∃ (n : ℕ) (b : Fin n → ℤ) (f : Fin n → OrderRow),
    (∀ i, f i ∈ S) ∧ ∀ z, r z = ∑ i, b i * f i z

theorem signed_support {R S : Set OrderRow} (hs : regularRows S) (d : SignedRows R S) :
    orderZeros R ⊆ orderZeros S ∧ orderPoles R ⊆ orderZeros S := by
  constructor
  · rintro z ⟨r,hr,hz⟩
    obtain ⟨n,b,f,hf,he⟩ := d r hr
    rw [he z] at hz
    obtain ⟨i,_,hi⟩ := signed_positive b (fun j => f j z)
      (fun j => hs (f j) (hf j) z) hz
    exact ⟨f i,hf i,hi⟩
  · rintro z ⟨r,hr,hz⟩
    obtain ⟨n,b,f,hf,he⟩ := d r hr
    rw [he z] at hz
    obtain ⟨i,_,hi⟩ := signed_negative b (fun j => f j z)
      (fun j => hs (f j) (hf j) z) hz
    exact ⟨f i,hf i,hi⟩

/-- BX06, equation (12). A pole of the correction can only lower the
order. The order of the left side scales by a strictly positive power. -/
theorem corrected_positive {n : ℕ} (b a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i)
    {m d e : ℤ} (hm : 0 < m) (hd : 0 < d) (he : e ≤ 0)
    (h : m * d = e + ∑ i, b i * a i) :
    ∃ i, 0 < b i ∧ 0 < a i := by
  have hp := mul_pos hm hd
  rw [h] at hp
  exact signed_positive b a ha (hp.trans_le (add_le_of_nonpos_left he))

/-- BX06, equation (10), after the local identities have supplied the
global signed order formula. No construction of continuation is assumed
to follow merely from the order formula. -/
theorem signed_union {R C : Set OrderRow} (hC : regularRows C) (d : SignedRows R C) :
    orderZeros C ∪ orderZeros R = orderZeros C := by
  ext z
  have hz : z ∈ orderZeros R → z ∈ orderZeros C := fun h => (signed_support hC d).1 h
  rw [Set.mem_union]
  exact ⟨fun h => h.elim id hz, fun h => Or.inl h⟩

/-- Only equalities of order rows enter here. For instance the trivial
character realizes the same row, without identifying its object type. -/
structure SectorOrders where
  zetaRows : Set OrderRow
  finiteRows : Set OrderRow
  artinRows : Set OrderRow
  cuspRows : Set OrderRow
  isobaricRows : Set OrderRow
  cuspRegular : regularRows cuspRows
  trivialCharacter : zetaRows ⊆ finiteRows
  reciprocity : finiteRows ⊆ artinRows
  degreeOne : finiteRows ⊆ cuspRows
  abelian : ∀ f ∈ finiteRows, ∃ g ∈ zetaRows,
    ∃ (n : ℕ) (other : Fin n → OrderRow), (∀ i, other i ∈ finiteRows) ∧
      ∀ z, g z = f z + ∑ i, other i z
  brauer : SignedRows artinRows finiteRows
  isobaric : ∀ g ∈ isobaricRows, ∃ (n : ℕ) (f : Fin n → OrderRow),
    (∀ i, f i ∈ cuspRows) ∧ ∀ z, g z = ∑ i, f i z

structure SectorData (Z F A C I : Set ℂ) : Prop where
  realize : ∃ d : SectorOrders,
    Z = orderZeros d.zetaRows ∧ F = orderZeros d.finiteRows ∧
    A = orderZeros d.artinRows ∧ C = orderZeros d.cuspRows ∧
    I = orderZeros d.isobaricRows

namespace SectorOrders
variable (d : SectorOrders)

theorem finite_regular : regularRows d.finiteRows :=
  fun f hf => d.cuspRegular f (d.degreeOne hf)

theorem zeta_finite : orderZeros d.zetaRows = orderZeros d.finiteRows := by
  refine Set.Subset.antisymm (orderZeros_mono d.trivialCharacter) ?_
  rintro z ⟨f,hf,hz⟩
  obtain ⟨g,hg,n,other,ho,he⟩ := d.abelian f hf
  refine ⟨g,hg,?_⟩
  rw [he z]
  exact add_pos_of_pos_of_nonneg hz
    (Finset.sum_nonneg fun i _ => d.finite_regular (other i) (ho i) z)

theorem finite_artin : orderZeros d.finiteRows = orderZeros d.artinRows :=
  Set.Subset.antisymm (orderZeros_mono d.reciprocity)
    (signed_support d.finite_regular d.brauer).1

theorem artin_poles : orderPoles d.artinRows ⊆ orderZeros d.zetaRows := by
  rw [d.zeta_finite]
  exact (signed_support d.finite_regular d.brauer).2

theorem isobaric_cusp : orderZeros d.isobaricRows ⊆ orderZeros d.cuspRows := by
  rintro z ⟨g,hg,hz⟩
  obtain ⟨n,f,hf,he⟩ := d.isobaric g hg
  rw [he z] at hz
  obtain ⟨i,hi⟩ := (unsigned_positive_iff (fun j => f j z)
    (fun j => d.cuspRegular (f j) (hf j) z)).mp hz
  exact ⟨f i,hf i,hi⟩

end SectorOrders

theorem sector_reduction {Z F A C I : Set ℂ} (s : SectorData Z F A C I) :
    Z = F ∧ F = A ∧ (Z ∪ F ∪ A ∪ C ∪ I) = C := by
  obtain ⟨d,rfl,rfl,rfl,rfl,rfl⟩ := s.realize
  refine ⟨d.zeta_finite,d.finite_artin,?_⟩
  rw [d.zeta_finite, ← d.finite_artin]
  ext z
  have hc : z ∈ orderZeros d.finiteRows → z ∈ orderZeros d.cuspRows :=
    fun h => orderZeros_mono d.degreeOne h
  have hi : z ∈ orderZeros d.isobaricRows → z ∈ orderZeros d.cuspRows :=
    fun h => d.isobaric_cusp h
  simp only [Set.mem_union]
  tauto

#print axioms signed_support
#print axioms corrected_positive
#print axioms signed_union
#print axioms SectorOrders.artin_poles
#print axioms sector_reduction

end CanonicalURH
