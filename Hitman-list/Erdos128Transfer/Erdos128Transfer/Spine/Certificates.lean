import Erdos128Transfer.Spine.Codegree
import Erdos128Transfer.Spine.Proportional
import Erdos128Transfer.Spine.Petersen
import Erdos128Transfer.Spine.Pentagon

/-! Explicit witness interfaces. A pentagon trial is a feasible normalized
half, with its cost multiplied by 160² for the charging calculation. -/
noncomputable section
open Finset
namespace Erdos128Transfer
variable {ι : Type*} [Fintype ι]

abbrev Profile (w : ι → ℝ) := {y : ι → ℝ // Half w y}

namespace Graph
variable (G : Graph ι)

def profileCost (w : ι → ℝ) (y : Profile w) : ℝ := G.cost y.val

structure PentagonData (w : ι → ℝ) where
  E : Finset ι
  weight : ι → ℝ
  extra : ι → ℝ
  missing : ι → ℝ
  K : ℝ
  L : ℝ
  J : ℝ
  wpos : ∀ i ∈ E, 0 ≤ weight i
  mpos : ∀ i ∈ E, 0 ≤ missing i
  Kpos : 0 ≤ K
  Lpos : 0 ≤ L
  small : (∑ i ∈ E, weight i) ≤ 1
  gap : ∀ i ∈ E, extra i * (29 - missing i) ≤ K
  cover : ∀ i ∈ E, 2 * (extra i)^2 ≤ 5*K
  loss : (∑ i ∈ E, weight i * missing i) + K ≤ L
  charge : 31*J ≤ (∑ i ∈ E, weight i) * L
  trial : Fin 10 → Profile w
  size : Fin 10 → ℝ
  mean : ∑ i, (size i - 64) = 0
  incidence : (∑ i, (160^2 * G.profileCost w (trial i) - Pentagon.ideal (size i))) ≤
    10 * (Pentagon.extraRate * ((∑ i ∈ E, weight i * extra i) + J) - (3/34)*L)

theorem sparse_pentagon {w : ι → ℝ} (p : G.PentagonData w) :
    ∃ y, Half w y ∧ G.cost y ≤ 1/50 := by
  have ht := Pentagon.total27 p.E p.weight p.extra p.missing p.K p.L p.J
    p.wpos (fun i hi => Pentagon.assignment26 (p.mpos i hi) (p.gap i hi) (p.cover i hi))
    p.small p.Kpos p.Lpos p.loss p.charge
  obtain ⟨i, hi⟩ := Pentagon.ten_choice_witness p.size
    (fun j => 160^2 * G.profileCost w (p.trial j)) p.L _ p.mean p.Lpos ht p.incidence
  refine ⟨(p.trial i).val, (p.trial i).property, ?_⟩
  change G.profileCost w (p.trial i) ≤ 1/50
  linarith only [hi]

theorem sparse_petersen {w : ι → ℝ} (p : Petersen.Certificate (G.profileCost w)) :
    ∃ y, Half w y ∧ G.cost y ≤ 1/50 := by
  obtain ⟨y, hy⟩ := Petersen.sparse_of_certificate p
  exact ⟨y.val, y.property, hy⟩

/-- Sufficient cases, with no necessity or exhaustiveness assertion. -/
inductive Test (w x : ι → ℝ) : Prop
  | cycle (p : G.PentagonData w)
  | petersen (p : Petersen.Certificate (G.profileCost w))
  | blocks (a b r : ι → ℝ) (hd : G.Blocks w a b r)
      (hlt : G.pair a r + (mass r)^2 / 16 < 2 * G.cost x)
  | proportional (a o : ι → ℝ) (p r : ℝ) (h : G.Proportional w a o p r)
      (hlt : p*G.pair o a - 2*G.cost x + (1/2-p*mass a)^2/4 < p*r*G.moment2 o a)
  | variance (hreg : ∀ j, G.degree w j = 1/3)
      (i : ι) (hi : 9/800 ≤ G.outsideVariance w i)
  | joint (z₁ z₂ : ι → ℝ) (hbox : Half w (x + (z₁+z₂)))
      (h₁ : Half w (x+z₁)) (h₂ : Half w (x+z₂))
      (loss₁ : G.cost x ≤ G.cost (x+z₁)) (loss₂ : G.cost x ≤ G.cost (x+z₂))
      (hgain : G.pair z₁ z₂ <
        (G.cost x - G.cost (x+z₁)) + (G.cost x - G.cost (x+z₂)))

theorem transfer_of_test {w x : ι → ℝ} (hw : mass w = 1) (hx : Half w x)
    (hq : 1/50 < G.cost x) (h : G.Test w x) : G.Strict24 w x := by
  cases h with
  | cycle p =>
    obtain ⟨y, hy, hc⟩ := G.sparse_pentagon p
    exact G.descent24 hx hy (hc.trans_lt hq)
  | petersen p =>
    obtain ⟨y, hy, hc⟩ := G.sparse_petersen p
    exact G.descent24 hx hy (hc.trans_lt hq)
  | blocks _ _ _ hd hlt => exact G.block_transfer hw hx hd hlt
  | proportional _ _ _ _ h hlt => exact G.moment_transfer hw hx h hlt
  | variance hr i hi => exact G.variance_transfer hw hx hr hq i hi
  | joint z₁ z₂ hb _ _ _ _ hg =>
    exact G.descent24 hx hb (by linarith only [hg, G.mixed x z₁ z₂])

end Graph
end Erdos128Transfer
