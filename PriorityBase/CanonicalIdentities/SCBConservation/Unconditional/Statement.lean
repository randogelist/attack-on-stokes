import SCBConservation.core

namespace SCBConservation.Unconditional

def Statement : Prop :=
  ∀ φ : F, φ.Closed →
    let S := HF.sentence φ
    Proves ZFC_CH S ↔ Proves ZFC S

end SCBConservation.Unconditional
