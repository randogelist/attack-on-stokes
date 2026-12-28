import Peng
import Midpoint
import Mesh
import Near
import Reciprocal

/-! A strict test using the squared comparison on the exact rational mesh. -/
noncomputable section
noncomputable def Peng.Mesh.point (i : ℕ) := (Peng.Mesh.num i:ℝ) / Peng.Mesh.den i

namespace Peng.Cert
open OMA.S_arxiv_2606_27606

/-- Strict midpoint estimate on each cell with the corresponding regularity
conditions. No ordering assumption on the rational endpoint data is needed. -/
def Samples : Prop :=
  ∀ i : Fin 51643,
    let a := Mesh.point i.val
    let b := Mesh.point (i.val+1)
    MidCheck a b

theorem scalar_of_samples (checks : Samples) : ScalarTest := by
  have hh := mids_cover Mesh.point 51642 (fun i hi =>
    checks ⟨i,Nat.lt_succ_of_le hi⟩)
  obtain ⟨h0,h1,h2,h3⟩ := Mesh.endpoints
  have hlo : Mesh.point 0 = 1 := by rw [Mesh.point,h0,h1];norm_num
  have hhi : Mesh.point (51642+1) = 640 := by
    change Mesh.point 51643 = 640
    rw [Mesh.point,h2,h3];norm_num
  rw [hlo,hhi] at hh
  exact fun r hr hu => hh r ⟨hr,hu⟩

theorem bound_of_scalar (ok : ScalarTest)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  peng_2002927 (ok.compact interp_le_m_near reciprocal_nonneg)
    positive_shifts N x hx cut

theorem bound_of_samples (checks : Samples)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  bound_of_scalar (scalar_of_samples checks) N x hx cut

end Peng.Cert
