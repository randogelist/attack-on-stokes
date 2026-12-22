import FRONTIER3.Spine.Fields
import FRONTIER3.Spine.Example

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace FRONTIER3

/-! FRONTIER3 public endpoints. E01 and E02 are finite identities.
E03 and the all-field statement require the two estimates stated in their types. -/

theorem E01 (d : ℕ → ℤ) (hd : LocalLaw d) (m : ℕ) :
    E d m = T d m + D d m + e m ∧ L d m = T d m - D d m + e m :=
  reconstruct d hd m

theorem E02 (d : ℕ → ℤ) (hd : LocalLaw d) (k c : ℕ) :
    M (fun m => L d m - R m) k c - M (fun m => E d m - R m) k c =
      2 * M (fun m => -D d m) k c := by
  rw [(channels d hd k c).1, (channels d hd k c).2, M_neg]
  ring

theorem E03 {fieldLaws : Prop}
    (upper : fieldLaws → LinearBound score)
    (lower : ¬ fieldLaws → Escape score) : Late score ↔ fieldLaws :=
  late_iff upper lower

theorem field_late_iff (f : ℕ → ℤ → ℤ) (r : ℕ → ℕ) {allFields : Prop}
    (upper : allFields → LinearBound (fieldScore f r))
    (lower : ¬ allFields → Escape (fieldScore f r)) :
    Late (fieldScore f r) ↔ allFields := late_iff upper lower


/-- Concrete specializations of the two finite endpoints. -/
theorem E01_cubic (m : ℕ) :
    E cubic m = T cubic m + D cubic m + e m ∧
    L cubic m = T cubic m - D cubic m + e m :=
  E01 cubic cubicLaw m

theorem E02_cubic (k c : ℕ) :
    M (fun m => L cubic m - R m) k c - M (fun m => E cubic m - R m) k c =
      2 * M (fun m => -D cubic m) k c :=
  E02 cubic cubicLaw k c

/-- The extra prefix criterion uses exactly the two hypotheses of E03. -/
theorem E03_blocks {fieldLaws : Prop}
    (upper : fieldLaws → LinearBound score)
    (lower : ¬ fieldLaws → Escape score) : BlockSupply score ↔ fieldLaws := by
  have gap : LinearBound score ∨ Escape score := by
    by_cases h : fieldLaws
    · exact Or.inl (upper h)
    · exact Or.inr (lower h)
  exact (blocks_iff_late gap).trans (E03 upper lower)

end FRONTIER3
end

#print axioms FRONTIER3.E01
#print axioms FRONTIER3.E02
#print axioms FRONTIER3.E03
#print axioms FRONTIER3.E01_cubic
#print axioms FRONTIER3.E02_cubic
#print axioms FRONTIER3.E03_blocks
