import Peng69

/-! Inspect full statements as well as axioms. A printed `Prop` argument
is a premise even when the theorem itself uses only standard axioms. -/

#check Peng.Critical.mix_bounds
#check Peng.Critical.critical_monotone
#check Peng.Critical.critical_monotone_remainder
#check Peng.Critical.variation_bound
#check Peng.Critical.critical_variation
#check Peng.Critical.critical_variation_strict
#check Peng.Critical.power_law
#check Peng.Critical.dilate_variation
#print Peng.Fourier.CompactScalar
#print Peng.Fourier.margin
#check Peng.Fourier.peng_200069
#check Peng.Fourier.peng_200069_remainder
#check Peng.Fourier.peng_two_of_remainder
#print Peng.Fourier.ChordCertificate
#check Peng.Fourier.bound_of_chords
#print Peng.Support.Plans103
#print Peng.Support.Funded
#check Peng.Support.support103_of_plans

#print axioms Peng.Critical.shell
#print axioms Peng.Critical.row
#print axioms Peng.Critical.mix_bounds
#print axioms Peng.Critical.eval_mix
#print axioms Peng.Critical.critical_monotone
#print axioms Peng.Critical.critical_monotone_remainder
#print axioms Peng.Critical.variation_bound
#print axioms Peng.Critical.variation_remainder
#print axioms Peng.Critical.critical_variation
#print axioms Peng.Critical.critical_variation_strict
#print axioms Peng.Critical.power_law
#print axioms Peng.Critical.dilate_variation_bound
#print axioms Peng.Critical.dilate_variation
#print axioms Peng.Critical.dilate_monotone
#print axioms Peng.Fourier.P_nonneg
#print axioms Peng.Fourier.diagonal_checked
#print axioms Peng.Fourier.ratio_tail
#print axioms Peng.Fourier.tests_of_compact
#print axioms Peng.Fourier.peng_200069
#print axioms Peng.Fourier.peng_200069_remainder
#print axioms Peng.Fourier.peng_two_of_remainder
#print axioms Peng.Chord.rectangle_positive
#print axioms Peng.Fourier.bound_of_chords
#print axioms Peng.Support.group_cost
#print axioms Peng.Support.payment
#print axioms Peng.Support.edge_bound
#print axioms Peng.Support.exact_of_funded
#print axioms Peng.Support.support103_of_plans
