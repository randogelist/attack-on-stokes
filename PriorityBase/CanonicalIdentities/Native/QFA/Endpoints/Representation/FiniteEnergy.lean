namespace QFA.Representation.FiniteEnergy

universe u v

/-- A sum of coordinate energies inherits any property containing zero and
closed under addition, also when the energies themselves are trajectories. -/
theorem sum_closed {ι : Type u} {E : Type v} [Zero E] [Add E] (P : E → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (energy : ι → E) (axes : List ι) (terms : ∀ i ∈ axes, P (energy i)) :
    P ((axes.map energy).sum) := by
  induction axes with
  | nil => exact zero
  | cons i rest ih =>
    exact add _ _ (terms i (.head _)) (ih (fun j hj => terms j (.tail _ hj)))

end QFA.Representation.FiniteEnergy
