import Spine.OMASun
import Spine.OMAIndex
import Spine.OMARotation

#print axioms OMA.diskStep1
#print axioms OMA.diskStep2
#print axioms OMA.diskStep3

theorem OMA.solution : OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal :=
  OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1.main OMA.diskStep1 OMA.diskStep2 OMA.diskStep3

#print axioms OMA.solution
