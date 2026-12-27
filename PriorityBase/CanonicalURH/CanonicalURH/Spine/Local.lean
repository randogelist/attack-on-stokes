import CanonicalURH.Spine.Germs

/-! BX06. At the level of identities on right half-planes, construct
both completions. A factor can be a cuspidal function or an order-zero
unit, so conductor corrections can be included as extra factors. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH.Registry
open Filter Topology
open scoped Classical

structure Factor where
  value : ℂ → ℂ
  mero : MeromorphicOn value Set.univ
  finite : ∀ z, meromorphicOrderAt value z ≠ ⊤

namespace Factor
variable {n : ℕ} (p : Fin n → Factor) (b : Fin n → ℤ)

def product : ℂ → ℂ := ∏ i, (p i).value ^ b i

theorem meromorphic_product : MeromorphicOn (product p b) Set.univ :=
  fun s hs => MeromorphicAt.prod (fun i _ => ((p i).mero s hs).zpow (b i))

theorem product_order (z : ℂ) :
    meromorphicOrderAt (product p b) z =
      ((∑ i, b i * (meromorphicOrderAt (p i).value z).untop₀ : ℤ) : WithTop ℤ) := by
  have hm (i : Fin n) := (p i).mero z (Set.mem_univ z)
  unfold product
  rw [meromorphicOrderAt_prod (fun i _ => (hm i).zpow (b i)), sumCast]
  apply Finset.sum_congr rfl
  intro i _
  rw [meromorphicOrderAt_zpow (hm i), WithTop.coe_mul,
    WithTop.coe_untop₀_of_ne_top ((p i).finite z)]

theorem product_finite (z : ℂ) : meromorphicOrderAt (product p b) z ≠ ⊤ := by
  rw [product_order]
  exact WithTop.coe_ne_top

theorem product_equation (q : Fin n → Factor) (e : Fin n → ℂ)
    (h : ∀ i, ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, (p i).value s = e i * (q i).value (1-s))
    (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, product p b s =
      (∏ i, e i ^ b i) * product q b (1-s) := by
  have hall : ∀ᶠ s in 𝓝[≠] z, ∀ i, (p i).value s = e i * (q i).value (1-s) :=
    Filter.eventually_all.mpr fun i => h i z
  filter_upwards [hall] with s hs
  simp [product, hs, mul_zpow, Finset.prod_mul_distrib]

end Factor

variable {D : Type*} (R : Registry D)

/-- The hypotheses concern the factors and the two initial germs.
Neither a continuation nor a zero bound for the motive is an input. -/
structure LocalData (d : D) where
  n : ℕ
  p : Fin n → Factor
  q : Fin n → Factor
  b : Fin n → ℤ
  e : Fin n → ℂ
  fromCusp : ∀ i, (∃ j : R.Completed, R.sector (R.descriptor j) = .cusp ∧
    (p i).value = j.val.2) ∨ ∀ z, meromorphicOrderAt (p i).value z = 0
  factors : ∀ i, ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, (p i).value s = e i * (q i).value (1-s)
  root : (∏ i, e i ^ b i) = R.phase d
  right : ∃ a : ℝ, ∀ z : ℂ, a < z.re → Factor.product p b z = R.germ d z
  dualRight : ∃ a : ℝ, ∀ z : ℂ, a < z.re → Factor.product q b z = R.germ (R.dual d) z

def LocalProducts : Prop := ∀ d, R.sector d = .motive → Nonempty (R.LocalData d)

theorem construct {d : D} (w : R.LocalData d) : R.Comp d (Factor.product w.p w.b) := by
  refine ⟨⟨Factor.meromorphic_product _ _, Factor.product_finite _ _, w.right⟩,
    Factor.product w.q w.b,
    ⟨Factor.meromorphic_product _ _, Factor.product_finite _ _, w.dualRight⟩, ?_⟩
  rw [← w.root]
  exact Factor.product_equation w.p w.b w.q w.e w.factors

theorem motive_total (p : R.LocalProducts) : R.MotiveTotal := by
  intro d hd
  obtain ⟨w⟩ := p d hd
  exact ⟨_,R.construct w⟩

theorem local_cover (hc : regularRows (R.rows .cusp)) (p : R.LocalProducts) :
    R.zeros .motive ⊆ R.zeros .cusp := by
  intro z hz
  obtain ⟨j,hj,hz⟩ := (R.zero_iff .motive z).mp hz
  obtain ⟨w⟩ := p _ hj
  let k : R.Completed := ⟨(R.descriptor j, Factor.product w.p w.b),R.construct w⟩
  have hk : R.marks k z := by
    change 0 < R.row k z
    rw [R.same_descriptor (j := k) (k := j) rfl]
    exact hz
  obtain ⟨hs,ho⟩ := (R.mark_iff k z).mp hk
  let a : Fin w.n → ℤ := fun i => (meromorphicOrderAt (w.p i).value z).untop₀
  have ha (i : Fin w.n) : 0 ≤ a i ∧ (0 < a i → z ∈ R.zeros .cusp) := by
    rcases w.fromCusp i with ⟨l,hl,he⟩ | he
    · have eq : a i = R.row l z := by simp only [a,he,row,if_pos hs]
      rw [eq]
      exact ⟨hc _ ⟨l,hl,rfl⟩ z, fun h => (R.zero_iff .cusp z).mpr ⟨l,hl,h⟩⟩
    · simp [a,he z]
  change 0 < (meromorphicOrderAt (Factor.product w.p w.b) z).untop₀ at ho
  rw [Factor.product_order, WithTop.untop₀_coe] at ho
  have hsum : 0 < ∑ i, w.b i * a i := ho
  obtain ⟨i,_,hi⟩ := signed_positive w.b a (fun i => (ha i).1) hsum
  exact (ha i).2 hi

theorem local_iff (s : R.Inputs) (c : R.ClassicalTotal)
    (hc : regularRows (R.rows .cusp)) (p : R.LocalProducts) :
    (R.CompleteURH ↔ R.Arithmetic) ∧ (R.Arithmetic ↔ Line (R.zeros .cusp)) := by
  have ht := R.total_split.mpr ⟨c,R.motive_total p⟩
  refine ⟨and_iff_right ht,?_⟩
  rw [R.arithmetic_iff, R.reduce s, Set.union_eq_self_of_subset_right (R.local_cover hc p)]

#print axioms Factor.product_equation
#print axioms construct
#print axioms motive_total
#print axioms local_cover
#print axioms local_iff

end CanonicalURH.Registry
end
