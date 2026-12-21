import Lib.Weil.MixedModel.ZeroTermLaw

-- Module overview moved to GRH/Guide/Lib.Weil.md under Lib.Weil.MixedModel.HyperbolicSplitting.

/-- The splitting of hyperbolic space of rank 2p over the zero space, with l the first p and k
the last p basis vectors. -/
noncomputable def hyperbolicSplitting E p [Field E] [CMType E] [WeilData E] [Fintype p] :
  (hypSpace E p).Splitting (stdSpace E Empty)
  p := by use .fromRows 0 1, .fromRows 1 0, 0 <;> first | (ext ⟨⟩; done) | simp +arith
