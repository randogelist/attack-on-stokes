import FrontierArchive.Reduced.ActualEquivalence
import FrontierArchive.FiniteChecker.BlockCertificate

namespace CollatzDaggerActual

/-- Equivalence for actual native minima, with the block and bases supplied. -/
theorem ACTUAL_COLLATZ_IFF_ROOT_QM28 : Collatz <-> RootQM28 :=
  collatz_iff_rootQM28 block_holds prefix_holds

/-- Equivalence for the explicit bounded progression witness on all inputs. -/
theorem ACTUAL_COLLATZ_IFF_BOUNDED_MONKS28 : Collatz <-> BoundedMonks28 :=
  collatz_iff_boundedMonks28 block_holds prefix_holds

theorem ACTUAL_ROOT_QM28_IFF_BOUNDED_MONKS28 :
    RootQM28 <-> BoundedMonks28 :=
  ACTUAL_COLLATZ_IFF_ROOT_QM28.symm.trans ACTUAL_COLLATZ_IFF_BOUNDED_MONKS28

theorem prefix_steps_le_128 : forall t : Fin 21, prefixSteps t <= 128 := by
  decide

end CollatzDaggerActual

#check CollatzDaggerActual.C
#check CollatzDaggerActual.NativeBadMinimum
#check CollatzDaggerActual.RootQM28
#check CollatzDaggerActual.BoundedMonks28
#check CollatzDaggerActual.block_holds
#check CollatzDaggerActual.prefix_certificate
#check CollatzDaggerActual.prefix_steps_le_128
#check CollatzDaggerActual.ACTUAL_COLLATZ_IFF_ROOT_QM28
#check CollatzDaggerActual.ACTUAL_COLLATZ_IFF_BOUNDED_MONKS28
#check CollatzDaggerActual.ACTUAL_ROOT_QM28_IFF_BOUNDED_MONKS28

#print axioms CollatzDaggerActual.block_holds
#print axioms CollatzDaggerActual.prefix_certificate
#print axioms CollatzDaggerActual.ACTUAL_COLLATZ_IFF_ROOT_QM28
#print axioms CollatzDaggerActual.ACTUAL_COLLATZ_IFF_BOUNDED_MONKS28
