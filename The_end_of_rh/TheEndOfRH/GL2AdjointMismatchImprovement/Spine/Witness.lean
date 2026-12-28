import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Core

/-!
BX06. A finite upper witness for the two-variable moment problem.

The eight probabilities use the common denominator obtained after
cancelling the gcd of the integer determinants. All rational identities
are rechecked below. Each node has two equally weighted orientations.
This construction concerns the moment problem alone.
-/

set_option autoImplicit false
namespace GL2Improvement

noncomputable section

open Filter
open scoped Topology

namespace Extremal

private inductive Node where
  | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8

private instance : Fintype Node := by
  classical
  refine ⟨{Node.n1, Node.n2, Node.n3, Node.n4, Node.n5, Node.n6, Node.n7, Node.n8}, ?_⟩
  intro n
  cases n <;> simp

private abbrev Site := Node × Bool

private def center : Node → ℝ
  | .n1 => 411929900 / 1000000000
  | .n2 => 411930000 / 1000000000
  | .n3 => 2089530900 / 1000000000
  | .n4 => 2089531000 / 1000000000
  | .n5 => 1324679895 / 1000000000
  | .n6 | .n7 => 2696416240 / 1000000000
  | .n8 => 100000000000000

private def joint : Node → ℝ
  | .n1 => center .n1 ^ 2
  | .n2 => center .n2 ^ 2
  | .n3 => center .n3 ^ 2
  | .n4 => center .n4 ^ 2
  | .n5 | .n8 => 0
  | .n6 => 4567430 / 1000000
  | .n7 => 4567431 / 1000000

private def offDiag : Node → ℝ
  | .n1 | .n2 | .n3 | .n4 => 0
  | .n5 | .n6 | .n7 | .n8 => 1

private def denom : ℝ :=
  202388485852480769427636706857492417038089395387225655399170956320534371241685659029774141995543336540589747071229082800000000000000000000000000000000

private def weight : Node → ℝ
  | .n1 =>
      103842831497797258296532838593011519988069592930005174990818587781576643431918776727535518800392269997515567984893548664553803151883195875004056000000
  | .n2 =>
      6399184292145130204028485946525094226263804880492096878830949408846689533888927043654602388889477517310506145414551308165984975845998058309024910000
  | .n3 =>
      26840331151902407496509430642416966118865706045532571938048812842283788075927901892403928564390680304942261845214965260213591275567351298309704000000
  | .n4 =>
      10224264457229860236468571549779702042358094998446012178103585868511147873098027451858783955924548723021218498863126730972154569971559593803417200000
  | .n5 =>
      50297403891492761429772166652816249586476633762157623917935923912664985638452386657042317990400000000000000000000000000000000000000000000000000000000
  | .n6 =>
      2106109898027433796703619776666172001582368704653466441050708529579667647994458400467279932399418934333062511542556835915571181196998566286584599689
  | .n7 =>
      2678360663885917967621593696276713074473194065938709054341663184628877980475638939879255261638050187228313219540102037320138452971051791100759150311
  | .n8 =>
      40724792442571059929541916932455101508890876238816865760231962858756392563844817186454140000

private theorem denom_pos : 0 < denom := by norm_num [denom]

private theorem weight_pos (j : Node) : 0 < weight j := by
  cases j <;> norm_num [weight]

private def blend (f : Node → ℝ) : ℝ :=
  (((weight .n1 * f .n1 + weight .n2 * f .n2) +
     (weight .n3 * f .n3 + weight .n4 * f .n4)) +
    ((weight .n5 * f .n5 + weight .n6 * f .n6) +
     (weight .n7 * f .n7 + weight .n8 * f .n8))) / denom

private theorem blend_pos (f : Node → ℝ) (hf : ∀ j, 0 ≤ f j) : 0 ≤ blend f := by
  have hw (j : Node) := mul_nonneg (weight_pos j).le (hf j)
  exact div_nonneg
    (add_nonneg
      (add_nonneg (add_nonneg (hw .n1) (hw .n2)) (add_nonneg (hw .n3) (hw .n4)))
      (add_nonneg (add_nonneg (hw .n5) (hw .n6)) (add_nonneg (hw .n7) (hw .n8))))
    denom_pos.le

private def symmMean (f : Site → ℝ) (n : Node) : ℝ :=
  (f (n, true) + f (n, false)) / 2

set_option maxHeartbeats 1500000 in
private def expect : (Site → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun f => blend (symmMean f)
  map_add' f g := by
    simp only [blend, symmMean, Pi.add_apply]
    ring
  map_smul' c f := by
    simp only [blend, symmMean, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private theorem expect_pos (f : Site → ℝ) (hf : ∀ a, 0 ≤ f a) : 0 ≤ expect f :=
  blend_pos (symmMean f) fun n =>
    div_nonneg (add_nonneg (hf (n,true)) (hf (n,false))) (by norm_num)

private def rad (n : Node) : ℝ := Real.sqrt (center n ^ 2 - joint n)

private theorem valid (n : Node) :
    0 ≤ center n ∧ 0 ≤ joint n ∧ 0 ≤ center n ^ 2 - joint n := by
  cases n <;> norm_num [center, joint]

private theorem rad_sq (n : Node) : rad n ^ 2 = center n ^ 2 - joint n :=
  Real.sq_sqrt (valid n).2.2

private theorem rad_le (n : Node) : rad n ≤ center n := by
  have hc := (valid n).1
  have hp := (valid n).2.1
  have hs := rad_sq n
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (hc.trans_lt h) hc)]

private def leftTrace : Site → ℝ
  | (n,true) => center n + rad n
  | (n,false) => center n - rad n

private def rightTrace : Site → ℝ
  | (n,true) => center n - rad n
  | (n,false) => center n + rad n

private theorem trace_nonneg (s : Site) : 0 ≤ leftTrace s ∧ 0 ≤ rightTrace s := by
  rcases s with ⟨n,b⟩
  have hm := sub_nonneg.mpr (rad_le n)
  have hp : 0 ≤ center n + rad n := add_nonneg (valid n).1 (Real.sqrt_nonneg _)
  cases b
  · exact ⟨hm,hp⟩
  · exact ⟨hp,hm⟩

/-- Symmetry under swapping the roots leaves nine distinct entries. -/
private inductive Pattern where
  | oo | ou | ow | uu | uv | uw | uz | ww | wz

private def kind : Label → Label → Pattern
  | .one, .one => .oo
  | .one, .u | .one, .v | .u, .one | .v, .one => .ou
  | .one, .w | .one, .z | .w, .one | .z, .one => .ow
  | .u, .u | .v, .v => .uu
  | .u, .v | .v, .u => .uv
  | .u, .w | .w, .u | .v, .z | .z, .v => .uw
  | .u, .z | .z, .u | .v, .w | .w, .v => .uz
  | .w, .w | .z, .z => .ww
  | .w, .z | .z, .w => .wz

private def value (a d : ℝ) : Pattern → ℝ
  | .oo => 1
  | .ou => a - 1
  | .ow => a ^ 2 + d - 3*a + 1
  | .uu => (a-1)^2 + d
  | .uv => (a-1)^2 - d
  | .uw => (a-1)*(a^2+d-3*a+1) + (2*a-3)*d
  | .uz => (a-1)*(a^2+d-3*a+1) - (2*a-3)*d
  | .ww => (a^2+d-3*a+1)^2 + (2*a-3)^2*d
  | .wz => (a^2+d-3*a+1)^2 - (2*a-3)^2*d

private def expected : Pattern → ℝ
  | .oo | .uu | .ww => 1
  | .ou | .ow | .uv | .uw | .uz | .wz => 0

private theorem expected_kind (i j : Label) : expected (kind i j) = target False i j := by
  cases i <;> cases j <;> simp [kind, expected, target, coincide]

set_option maxHeartbeats 3000000 in
private theorem average_row (i j : Label) (n : Node) :
    symmMean (fun s => row leftTrace rightTrace i s * row leftTrace rightTrace j s) n =
      value (center n) (center n ^ 2 - joint n) (kind i j) := by
  rw [← rad_sq n]
  cases i <;> cases j <;>
    simp only [symmMean, row, leftTrace, rightTrace, adj, fourth, kind, value] <;> ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
/-- Integer probability verification after eliminating the square roots.
The constant entry also verifies that the weights sum to one. -/
private theorem evaluate (q : Pattern) :
    blend (fun n => value (center n) (center n ^ 2 - joint n) q) = expected q := by
  cases q <;> norm_num [blend, value, expected, center, joint, weight, denom]

private theorem gram_entry (i j : Label) :
    expect (fun s => row leftTrace rightTrace i s * row leftTrace rightTrace j s) =
      target False i j := by
  change blend (symmMean (fun s =>
    row leftTrace rightTrace i s * row leftTrace rightTrace j s)) = _
  rw [show symmMean (fun s => row leftTrace rightTrace i s * row leftTrace rightTrace j s) =
    (fun n => value (center n) (center n ^ 2 - joint n) (kind i j)) from
    funext (average_row i j)]
  exact (evaluate (kind i j)).trans (expected_kind i j)

private theorem witness_gram :
    GramAt (fun _ => expect) leftTrace rightTrace False := by
  intro i j
  simp only [gram_entry i j]
  exact tendsto_const_nhds

private theorem disagreement (n : Node) (b : Bool) :
    mismatch (leftTrace (n,b)) (rightTrace (n,b)) = offDiag n := by
  by_cases h : center n ^ 2 - joint n = 0
  · have hr : rad n = 0 := by simp [rad, h]
    have ho : offDiag n = 0 := by
      cases n <;> first | rfl | norm_num [center, joint] at h
    cases b <;> simp [mismatch, leftTrace, rightTrace, hr, ho]
  · have hr : 0 < rad n := Real.sqrt_pos.2 (lt_of_le_of_ne (valid n).2.2 (Ne.symm h))
    have ho : offDiag n = 1 := by
      cases n <;> first | rfl | norm_num [center, joint] at h
    have hne : leftTrace (n,b) ≠ rightTrace (n,b) := by
      intro he
      cases b <;> simp only [leftTrace, rightTrace] at he <;> linarith
    simp only [mismatch, if_neg hne, ho]

set_option maxHeartbeats 1500000 in
private theorem upper_mass : expect (fun s => mismatch (leftTrace s) (rightTrace s)) <
    272159131095802 / 1000000000000000 := by
  have e : symmMean (fun s => mismatch (leftTrace s) (rightTrace s)) = offDiag := by
    funext n
    simp only [symmMean, disagreement]
    ring
  change blend (symmMean (fun s => mismatch (leftTrace s) (rightTrace s))) < _
  rw [e]
  norm_num [blend, offDiag, weight, denom]

end Extremal

open Extremal

/-- BX06, upper half of the moment bracket. The support consists of
eight nodes, each in both orientations. -/
theorem upperWitness :
    ∃ (ι : Type) (_ : Fintype ι) (x y : ι → ℝ) (E : (ι → ℝ) →ₗ[ℝ] ℝ),
      (∀ a, 0 ≤ x a) ∧ (∀ a, 0 ≤ y a) ∧ (∀ f, (∀ a, 0 ≤ f a) → 0 ≤ E f) ∧
      GramAt (fun _ => E) x y False ∧
      E (fun a => mismatch (x a) (y a)) < 272159131095802 / 1000000000000000 :=
  ⟨Site, inferInstance, leftTrace, rightTrace, expect, fun s => (trace_nonneg s).1,
    fun s => (trace_nonneg s).2, expect_pos, witness_gram, upper_mass⟩

end
end GL2Improvement
