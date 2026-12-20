import QQRH_PartB.Spine.Assembly

/-! Part B against the frozen CX_this. The three arguments are the
    remaining formalizations of the paper estimates, recorded in §12.
    No project instance of any of these estimates is postulated here. -/

namespace QQRHPrimeRootArithmetic.PartB

theorem partB (R : TermRounding) (M : XiMass) (G : PrimeGaussian) :
    CX_this score :=
  ⟨frozenBX R M G, factor16 R M G⟩

end QQRHPrimeRootArithmetic.PartB

#check QQRHPrimeRootArithmetic.PartB.partB
#print axioms QQRHPrimeRootArithmetic.PartB.jump14
#print axioms QQRHPrimeRootArithmetic.PartB.factor16
#print axioms QQRHPrimeRootArithmetic.PartB.partB
