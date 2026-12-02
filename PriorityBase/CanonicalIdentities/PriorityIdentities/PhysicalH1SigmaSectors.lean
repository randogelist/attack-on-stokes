import MethbokeAddon.QuasiFeffermanA.PhysicalH1SigmaSectors

open scoped BigOperators

namespace MethbokeAddon.QuasiFeffermanA

example (u : PhysicalH1Sigma) :
    (∑ i : Fin 6, ‖physicalH1SigmaSector i u‖ ^ 2) = ‖u‖ ^ 2 :=
  sum_norm_physicalH1SigmaSector_sq u

end MethbokeAddon.QuasiFeffermanA

#print axioms MethbokeAddon.QuasiFeffermanA.sum_norm_physicalH1SigmaSector_sq
