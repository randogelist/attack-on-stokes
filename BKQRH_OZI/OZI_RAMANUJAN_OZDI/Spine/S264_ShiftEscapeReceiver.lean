import OZI_RAMANUJAN_OZDI.Spine.S211_InterpolationReceiver

namespace OZI_RAMANUJAN_OZDI

/- S258–S263: ordinary-germ adapter and analytical shift escape
paper spine. Native adapter not yet integrated.
S265: OZI–GRC numerical shift stability remains OPEN. -/

theorem shift_escape_receiver
    {P : Type*}
    (S : P → P)
    (relation : P → Prop)
    (hStable : ∀ p, relation p → relation (S p))
    (hEscape : ∀ p, relation p →
      ∃ n : ℕ, ¬ relation (S^[n] p)) :
    ∀ p, ¬ relation p := by
  intro p hp
  have hAll : ∀ n : ℕ, relation (S^[n] p) := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hStable _ ih
  obtain ⟨n, hn⟩ := hEscape p hp
  exact hn (hAll n)

#print axioms shift_escape_receiver
end OZI_RAMANUJAN_OZDI
