import CollatzMonks.R5.Spine.Amplification
import CollatzMonks.R4.Spine.Gap

namespace CollatzMonks.R5
open Filter

theorem main (h : CX_0) : Collatz := by
  obtain ⟨D,_,hd⟩ := linear_amplification
  intro n hn
  by_contra hf
  have ht : Tendsto (fun m => frac m (clock m)) atTop (nhds 0) := h
  have hz := ht.const_mul ((D:ℝ)*n)
  rw [mul_zero] at hz
  obtain ⟨m,hm,hl⟩ := ((hd n hn hf).and
    ((tendsto_order.1 hz).2 1 (by norm_num))).exists
  exact (hm (clock m)).not_ge hl.le

theorem sparse (h : CX_0) : R4.Sparse :=
  R4.sparse_iff.mpr (main h)

#print axioms CollatzMonks.R5.linear_amplification
#print axioms CollatzMonks.R5.main
#print axioms CollatzMonks.R5.sparse

end CollatzMonks.R5
