import BKQRH_DUAL_HB.Spine.B07_LocalCoverReceiver

noncomputable section
namespace BKQRHDualHB
open CX01OZDI BKQ BKQ.RHRamanujan

def kernel (p : Poly) (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1 / 2)^2 - (displacement (localEnergy p n) : ℂ)^2

def kernelFamily : OZDI.ZeroFamily where
  Object := { q : Poly × ℕ // RRMinimal q.1 ∧ 0 < localEnergy q.1 q.2 }
  zero q s := kernel q.val.1 q.val.2 s = 0

def URH_kernel : Prop := OZDI.URH kernelFamily

theorem kernel_cover : LocalCover kernelFamily := by
  intro p hp n he
  refine ⟨⟨(p,n), hp, he⟩, ?_⟩
  change kernel p n ((1 / 2 : ℂ) + (displacement (localEnergy p n) : ℂ)) = 0
  unfold kernel
  ring

theorem kernel_urh_to_ozdi (h : URH_kernel) : OZDI.Statement :=
  local_cover_to_ozdi kernelFamily h kernel_cover

theorem kernel_urh_of_ozdi (h : OZDI.Statement) : URH_kernel := by
  intro q s hz
  exact False.elim (q.property.1.1
    (relation_zero_of_ozdi h q.val.1 q.property.1.2.1))

theorem kernel_urh_iff_ozdi : URH_kernel ↔ OZDI.Statement :=
  ⟨kernel_urh_to_ozdi, kernel_urh_of_ozdi⟩

theorem kernel_transfer (h : URH_kernel) :
    AllOddIrrational ↔ OZDI.Statement := by
  -- The reverse implication uses the native odd-value projection.
  exact ⟨fun _ => kernel_urh_to_ozdi h, fun _ => by
    exact all_odd_of_ozdi (kernel_urh_to_ozdi h)⟩

end BKQRHDualHB
#print axioms BKQRHDualHB.kernel_urh_iff_ozdi
#print axioms BKQRHDualHB.kernel_transfer
