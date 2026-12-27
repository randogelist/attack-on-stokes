import CanonicalURH.Spine.Germs

/-! Derive the two geometric symmetries from arithmetic germ data.
The phase is used only through its nonvanishing. -/
set_option autoImplicit false
noncomputable section
namespace CanonicalURH.Registry
open Filter Topology
variable {D : Type*} (R : Registry D)

/-- A sufficient form of the sector data using only the actual registry
rows. In particular no abstract replacement of the zero sets is needed. -/
structure ClassicalData : Prop where
  regular : regularRows (R.rows .cusp)
  trivialCharacter : R.rows .zeta ⊆ R.rows .finiteHecke
  reciprocity : R.rows .finiteHecke ⊆ R.rows .artin
  degreeOne : R.rows .finiteHecke ⊆ R.rows .cusp
  abelian : ∀ f ∈ R.rows .finiteHecke, ∃ g ∈ R.rows .zeta,
    ∃ (n : ℕ) (u : Fin n → OrderRow), (∀ i, u i ∈ R.rows .finiteHecke) ∧
      ∀ z, g z = f z + ∑ i, u i z
  brauer : R.ProductPresentation .artin .finiteHecke
  isobaric : ∀ g ∈ R.rows .isobaric, ∃ (n : ℕ) (f : Fin n → OrderRow),
    (∀ i, f i ∈ R.rows .cusp) ∧ ∀ z, g z = ∑ i, f i z

theorem classical_inputs (p : R.ClassicalData) : R.Inputs := by
  let d : SectorOrders :=
    ⟨R.rows .zeta, R.rows .finiteHecke, R.rows .artin, R.rows .cusp, R.rows .isobaric,
      p.regular, p.trivialCharacter, p.reciprocity, p.degreeOne, p.abelian,
      R.product_signed p.brauer, p.isobaric⟩
  exact ⟨⟨d,rfl,rfl,rfl,rfl,rfl⟩⟩

#print axioms classical_inputs

/-- No condition on zeros in the translation or duality laws. -/
structure CuspLaws : Prop where
  dual : ∀ d, R.sector d = .cusp → R.sector (R.dual d) = .cusp
  translate : ∀ d, R.sector d = .cusp → ∀ u : ℂ, u.re = 0 →
    ∃ d' : D, R.sector d' = .cusp ∧
      ∃ a : ℝ, ∀ s : ℂ, a < s.re → R.germ d' s = R.germ d (s+u)

theorem continue_mark (c : R.ClassicalTotal) {d : D} (hd : R.sector d = .cusp)
    {f : ℂ → ℂ} (h : R.Continues d f) {z : ℂ} (hs : 0 < z.re ∧ z.re < 1)
    (hz : 0 < (meromorphicOrderAt f z).untop₀) : z ∈ R.zeros .cusp := by
  obtain ⟨g,hg⟩ := c d (by rw [hd]; decide)
  obtain ⟨a,ha⟩ := h.2.2
  obtain ⟨b,hb⟩ := hg.1.2.2
  have eq : ∀ s : ℂ, max a b < s.re → g s = f s := by
    intro s he
    rw [hb s ((le_max_right a b).trans_lt he), ha s ((le_max_left a b).trans_lt he)]
  let j : R.Completed := ⟨(d,g),hg⟩
  refine (R.zero_iff .cusp z).mpr ⟨j,hd,(R.mark_iff j z).mpr ⟨hs,?_⟩⟩
  change 0 < (meromorphicOrderAt g z).untop₀
  rwa [meromorphicOrderAt_congr (germs_eq hg.1.1 h.1 eq z)]

theorem reflected_order {d : D} {f g : ℂ → ℂ} (z : ℂ)
    (h : ∀ᶠ s in 𝓝[≠] z, f s = R.phase d * g (1-s)) :
    meromorphicOrderAt f z = meromorphicOrderAt g (1-z) := by
  let m := fun s : ℂ => 1-s
  have dm : HasDerivAt m (-1) z := (hasDerivAt_id' z).const_sub (1 : ℂ)
  have dn : deriv m z ≠ 0 := by rw [dm.deriv]; norm_num
  have hm : AnalyticAt ℂ m z := by unfold m; fun_prop
  have hn : R.phase d ≠ 0 := by
    intro he
    have hu := R.unitary d
    rw [he, norm_zero] at hu
    exact zero_ne_one hu
  calc
    _ = meromorphicOrderAt ((fun _ : ℂ => R.phase d) * (g ∘ m)) z :=
      meromorphicOrderAt_congr h
    _ = meromorphicOrderAt (g ∘ m) z :=
      meromorphicOrderAt_mul_of_ne_zero analyticAt_const hn
    _ = _ := meromorphicOrderAt_comp_of_deriv_ne_zero hm dn

theorem reflected (c : R.ClassicalTotal) (laws : R.CuspLaws) {z : ℂ}
    (hz : z ∈ R.zeros .cusp) : 1-z ∈ R.zeros .cusp := by
  obtain ⟨j,hj,hz⟩ := (R.zero_iff .cusp z).mp hz
  obtain ⟨hs,ho⟩ := (R.mark_iff j z).mp hz
  obtain ⟨g,hg,hfe⟩ := j.property.2
  rw [R.reflected_order (d := j.val.1) (f := j.val.2) (g := g) z (hfe z)] at ho
  refine R.continue_mark c (laws.dual _ hj) hg ?_ ho
  rw [Complex.sub_re,Complex.one_re]
  constructor <;> linarith [hs.1,hs.2]

theorem translated (c : R.ClassicalTotal) (laws : R.CuspLaws) {z w : ℂ}
    (hz : z ∈ R.zeros .cusp) (he : z.re = w.re) : w ∈ R.zeros .cusp := by
  obtain ⟨j,hj,hz⟩ := (R.zero_iff .cusp z).mp hz
  obtain ⟨hs,ho⟩ := (R.mark_iff j z).mp hz
  let u := z-w
  have hu : u.re = 0 := by simp [u,he]
  obtain ⟨d,hd,a,ha⟩ := laws.translate j.val.1 hj u hu
  obtain ⟨b,hb⟩ := j.property.1.2.2
  have hc : R.Continues d (j.val.2 ∘ (· + u)) := by
    refine ⟨?_,?_,max a b,?_⟩
    · intro s _
      exact meromorphicAt_comp_add_const_iff_meromorphicAt.mpr
        (j.property.1.1 _ (Set.mem_univ _))
    · intro s
      rw [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
      exact j.property.1.2.1 _
    · intro s h
      rw [Function.comp_apply, ha s ((le_max_left a b).trans_lt h)]
      apply hb
      rw [Complex.add_re, hu, add_zero]
      exact (le_max_right a b).trans_lt h
  refine R.continue_mark c hd hc (z := w) (by rwa [← he]) ?_
  rwa [meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt,
    show w + u = z by unfold u; ring]

theorem cusp_twists (c : R.ClassicalTotal) (laws : R.CuspLaws)
    (seed : ∃ z ∈ R.zeros .cusp, z.re = 1/2) : Twists (R.zeros .cusp) := by
  refine ⟨?_, fun {_ _} hz he => R.translated c laws hz he,
    fun {_} hz _ => R.reflected c laws hz, seed⟩
  intro z hz
  obtain ⟨j,_,hj⟩ := (R.zero_iff .cusp z).mp hz
  exact ((R.mark_iff j z).mp hj).1

#print axioms reflected_order
#print axioms translated
#print axioms cusp_twists

end CanonicalURH.Registry
end
