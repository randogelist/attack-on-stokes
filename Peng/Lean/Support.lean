import SupportEdge
import SupportPay

/-! A purely combinatorial sufficient condition for support-restricted
factor two. Neither of the two witnesses depends on the amplitudes. -/
noncomputable section
namespace Peng.Support
open Finset OMA.S_arxiv_2606_27606

def Funded (S : Finset ℕ) : Prop :=
  ∃ w, EdgeCertificate S w ∧ Nonempty (Plan S w)

theorem exact_of_funded (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (funded : Funded ((Icc 1 N).filter (fun a => 0 < x a))) :
    C N x ≤ 2*A N x*E3 N x := by
  obtain ⟨w, cert, ⟨p⟩⟩ := funded
  have he := edge_bound N x hx cut w cert
  have hp := payment p (z := y x) (fun i => mul_nonneg (Nat.cast_nonneg _) (hx i))
  dsimp only [pair] at hp
  dsimp only at he
  linarith only [he,hp]

/-- Remaining witness construction for the paper's support theorem. -/
def Plans103 : Prop :=
  ∀ S : Finset ℕ, (∀ a ∈ S, 1 ≤ a) → S.card ≤ 103 → Funded S

theorem support103_of_plans (plans : Plans103)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (size : ((Icc 1 N).filter (fun a => 0 < x a)).card ≤ 103) :
    C N x ≤ 2*A N x*E3 N x :=
  exact_of_funded N x hx cut (plans _ (fun _ ha =>
    (mem_Icc.mp (mem_filter.mp ha).1).1) size)

end Peng.Support
