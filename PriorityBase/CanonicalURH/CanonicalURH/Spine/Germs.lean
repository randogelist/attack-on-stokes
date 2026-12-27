import CanonicalURH.Spine.Registry

/-! Continuation uniqueness and signed orders for a meromorphic product.
The identity theorem argument generalizes the project's ProviderRH07Euler.germs
to arbitrary right half-planes. The order calculation follows ArtinIntrinsic. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH.Registry
open Filter Topology
open scoped Classical

variable {D : Type*} (R : Registry D)

theorem germs_eq {f g : ℂ → ℂ} (hf : MeromorphicOn f Set.univ)
    (hg : MeromorphicOn g Set.univ) {b : ℝ} (e : ∀ s : ℂ, b < s.re → f s = g s)
    (z : ℂ) : f =ᶠ[𝓝[≠] z] g := by
  have hd : MeromorphicOn (f - g) Set.univ := fun x hx => (hf x hx).sub (hg x hx)
  let a : ℂ := ↑(b+1 : ℝ)
  have ht : meromorphicOrderAt (f - g) a = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have ho : IsOpen {s : ℂ | b < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have ha : a ∈ {s : ℂ | b < s.re} := by
      change b < a.re
      rw [show a.re = b + 1 from Complex.ofReal_re _]
      linarith
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha)] with s hs
    exact sub_eq_zero.mpr (e s hs)
  have hz : meromorphicOrderAt (f - g) z = ⊤ := by
    by_contra hn
    exact hd.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ a) hn ht
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz] with s hs
  exact sub_eq_zero.mp hs

theorem same_descriptor {j k : R.Completed} (h : R.descriptor j = R.descriptor k) :
    R.row j = R.row k := by
  obtain ⟨hj,_,a,he⟩ := j.property.1
  obtain ⟨hk,_,b,hf⟩ := k.property.1
  have eq : ∀ z : ℂ, max a b < z.re → j.val.2 z = k.val.2 z := by
    intro z hz
    change j.val.1 = k.val.1 at h
    rw [he z ((le_max_left a b).trans_lt hz), hf z ((le_max_right a b).trans_lt hz), h]
  funext z
  unfold row
  rw [meromorphicOrderAt_congr (germs_eq hj hk eq z)]

theorem sumCast {n : ℕ} (f : Fin n → ℤ) (S : Finset (Fin n)) :
    ((∑ i ∈ S, f i : ℤ) : WithTop ℤ) = ∑ i ∈ S, (f i : WithTop ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add, ih]

/-- From equality on a right half-plane to the signed identity everywhere.
Negative exponents are allowed. The constituent functions are the actual
completions carried by the registry. -/
theorem signed_row (j : R.Completed) {n : ℕ} (p : Fin n → R.Completed)
    (b : Fin n → ℤ) {a : ℝ}
    (e : ∀ s : ℂ, a < s.re → j.val.2 s =
      (∏ i : Fin n, ((p i).val.2) ^ (b i)) s) (z : ℂ) :
    R.row j z = ∑ i, b i * R.row (p i) z := by
  by_cases hs : 0 < z.re ∧ z.re < 1
  · have hm (i : Fin n) := (p i).property.1.1 z (Set.mem_univ z)
    have hg : MeromorphicOn (∏ i : Fin n, ((p i).val.2) ^ (b i)) Set.univ := by
      intro s h
      exact MeromorphicAt.prod (fun i _ => ((p i).property.1.1 s h).zpow (b i))
    simp only [row, if_pos hs]
    apply WithTop.coe_injective
    rw [WithTop.coe_untop₀_of_ne_top (j.property.1.2.1 z),
      meromorphicOrderAt_congr (germs_eq j.property.1.1 hg e z),
      meromorphicOrderAt_prod (fun i _ => (hm i).zpow (b i)), sumCast]
    apply Finset.sum_congr rfl
    intro i _
    rw [meromorphicOrderAt_zpow (hm i), WithTop.coe_mul,
      WithTop.coe_untop₀_of_ne_top ((p i).property.1.2.1 z)]
  · simp [row, hs]

def ProductPresentation (k l : Sector) : Prop :=
  ∀ j : R.Completed, R.sector (R.descriptor j) = k →
    ∃ (n : ℕ) (p : Fin n → R.Completed) (b : Fin n → ℤ) (a : ℝ),
      (∀ i, R.sector (R.descriptor (p i)) = l) ∧
      ∀ s : ℂ, a < s.re → j.val.2 s = (∏ i, ((p i).val.2) ^ (b i)) s

theorem product_signed {k l : Sector} (e : R.ProductPresentation k l) :
    SignedRows (R.rows k) (R.rows l) := by
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨n,p,b,a,hp,he⟩ := e j hj
  exact ⟨n,b,fun i => R.row (p i), fun i => ⟨p i,hp i,rfl⟩, R.signed_row j p b he⟩

/-- This variant takes a signed presentation of each motivic row.
Existence for every descriptor remains explicit. -/
theorem signed_motive (hc : regularRows (R.rows .cusp))
    (p : R.ProductPresentation .motive .cusp) (data : R.Inputs) :
    R.CompleteURH ↔ R.Total ∧ Line (R.zeros .cusp) := by
  rw [CompleteURH, R.arithmetic_iff, R.reduce data]
  have h : R.zeros .cusp ∪ R.zeros .motive = R.zeros .cusp :=
    signed_union hc (R.product_signed p)
  rw [h]

#print axioms same_descriptor
#print axioms signed_row
#print axioms product_signed
#print axioms signed_motive

end CanonicalURH.Registry
end
