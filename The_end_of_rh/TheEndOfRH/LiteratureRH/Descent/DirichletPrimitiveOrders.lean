import TheEndOfRH.LiteratureRH.Descent.DirichletProductTransfer

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DirichletPrimitiveOrders
open Filter ProviderRH08Dirichlet DirichletAllLevels DirichletCharacter
open scoped Topology

def correction (D : Label) (s : ℂ) : ℂ :=
  ∏ p ∈ D.q.primeFactors, (1 - D.χ.primitiveCharacter p * (p : ℂ) ^ (-s))

theorem correctionEntire (D : Label) : Differentiable ℂ (correction D) := by
  unfold correction
  refine Differentiable.fun_finsetProd (fun p hp => ?_)
  letI : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  fun_prop

theorem correctionOrder (D : Label) (s : ℂ) (hs : 0 < s.re) :
    meromorphicOrderAt (correction D) s = 0 := by
  letI := D.positive
  letI : NeZero D.χ.conductor := ⟨D.χ.conductor_ne_zero⟩
  have hd := correctionEntire D
  have hn : correction D s ≠ 0 := by
    unfold correction
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      localUnit D.χ.primitiveCharacter p (Nat.prime_of_mem_primeFactors hp) s hs
  have ha := hd.differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hn]
  simp

theorem order (D : Label) (s : ℂ) (hs : InCriticalStrip s) :
    meromorphicOrderAt (value D) s = meromorphicOrderAt (prim D).value s := by
  letI := D.positive
  letI : NeZero D.χ.conductor := ⟨D.χ.conductor_ne_zero⟩
  have he : value D =ᶠ[𝓝[≠] s] (prim D).value * correction D := by
    have ho : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    have hmem : s ∈ {z : ℂ | z.re < 1} := hs.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hmem)] with z hz
    have h1 : z ≠ 1 := by
      change z.re < 1 at hz
      intro e
      rw [e, Complex.one_re] at hz
      exact lt_irrefl _ hz
    have h := LFunction_changeLevel D.χ.conductor_dvd_level D.χ.primitiveCharacter
      (s := z) (.inr h1)
    rw [changeLevel_primitiveCharacter] at h
    exact h
  have hm : MeromorphicAt (prim D).value s :=
    (ProviderRH07.analytic ProviderRH10.family (prim D) s hs).meromorphicAt
  have hc : MeromorphicAt (correction D) s := ((correctionEntire D).differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)).meromorphicAt
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_mul hm hc, correctionOrder D s hs.1,
    add_zero]

/-- Replace all levels by primitive factors without altering any signed order. -/
def primitiveSupply {B : NativeArtinMeromorphicFamily}
    (P : BrauerGermFactorization allLevels B) :
    BrauerOrderSupply ProviderRH10.family (ArtinIntrinsic.orders B) where
  heckeOrder := (ArtinSignedProducts.provider ProviderRH10.family).heckeOrder
  order_readout := (ArtinSignedProducts.provider ProviderRH10.family).order_readout
  count := P.count
  factor := fun L i => prim (P.factors L i)
  exponent := P.exponent
  signed_identity := by
    intro L s hs
    have h := (ProviderRH07.brauer P (ArtinIntrinsic.readout P)).signed_identity L s hs
    refine h.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : WithTop ℤ => P.exponent L i * x.untop₀)
      (order (P.factors L i) s hs)

def signedProducts :
    BrauerOrderSupply ProviderRH10.family
      (ArtinIntrinsic.orders (ArtinSignedProducts.products allLevels)) :=
  primitiveSupply (ArtinSignedProducts.germs allLevels)

#print axioms primitiveSupply
#print axioms signedProducts
#print axioms correctionOrder
#print axioms order
end TheEndOfRH.LiteratureRH.Descent.DirichletPrimitiveOrders
