import RoyalCourtWOB.Spine.BX02
import RoyalCourtWOB.Spine.Requests
import RoyalCourtWOB.Spine.Refine

/-!
BX03. A countable presentation of the product calculation.
The input for each digit is a count table. A split can discard arbitrarily
little collision mass. A box can freeze one digit. The proofs below
select the color, the refinements and an unbounded sequence of digits.

To instantiate this in a forcing model one still needs the actual
cylinder tables, perfect intersections and ground absoluteness of the
least-code recursion. No closure under arbitrary new sequences is used.
-/

namespace RoyalCourtWOB.ProductModel

set_option autoImplicit false
noncomputable section

universe v w

/-- State codes describe finite collections of disjoint cylinders and
a fair schedule of leaves. One split per round suffices if no surviving
leaf waits forever. No lower bound after a refinement is postulated. -/
structure CylinderBoard where
  root : ℕ
  law : ℕ → Bool → Moments
  initial : ∀ n, ∃ b, 1/2 ≤ (law root b).mass n
  split : ℕ → ℕ → Prop
  freeze : ℕ → Bool → ℕ → ℕ → Prop
  duplicate : ∀ s b (ε : ℚ), 0 < ε →
    ∃ (l : ℕ) (t : Fin l → ℕ), (∀ j, split s (t j)) ∧
      ∀ n, SplitTable ((law s b).mass n) ε (fun j => (law (t j) b).mass n)
  partition : ∀ s b n, ∃ (l : ℕ) (t : Fin l → ℕ), (∀ j, freeze s b n (t j)) ∧
    ∀ k, Cover ((law s b).joint n k) (fun j => (law (t j) b).mass k)

namespace CylinderBoard

variable (A : CylinderBoard)

def Live (b : Bool) (d : Set ℕ) (s : ℕ) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ Often (fun n => n ∈ d ∧ δ ≤ (A.law s b).mass n)

theorem start {d : Set ℕ} (hi : d.Infinite) : ∃ b, A.Live b d A.root := by
  have h : Often (fun n => ∃ b, n ∈ d ∧ 1/2 ≤ (A.law A.root b).mass n) := by
    intro k
    have hex : ∃ n ≥ k, n ∈ d := by
      by_contra hn
      apply hi
      apply (Set.finite_Iio k).subset
      intro n hm
      exact lt_of_not_ge (fun hk => hn ⟨n,hk,hm⟩)
    obtain ⟨n,hk,hn⟩ := hex
    obtain ⟨b,hb⟩ := A.initial n
    exact ⟨n,hk,b,hn,hb⟩
  obtain ⟨b,hb⟩ := often_finite (p := fun b n => n ∈ d ∧ 1/2 ≤ (A.law A.root b).mass n) h
  exact ⟨b,1/2,by norm_num,hb⟩

variable {b : Bool} {d : Set ℕ} {s : ℕ}

theorem split_live (h : A.Live b d s) : ∃ t, A.split s t ∧ A.Live b d t := by
  obtain ⟨δ,hd,hf⟩ := h
  obtain ⟨l,t,ht,hc⟩ := A.duplicate s b (δ^2/2) (by positivity)
  have he : Often (fun n => ∃ j, n ∈ d ∧ δ^2/4 ≤ (A.law (t j) b).mass n) := by
    apply hf.mono
    rintro n ⟨hn,hb⟩
    obtain ⟨j,hj⟩ := BX02_split hd hb (hc n)
    exact ⟨j,hn,hj⟩
  obtain ⟨j,hj⟩ := often_finite
    (p := fun j n => n ∈ d ∧ δ^2/4 ≤ (A.law (t j) b).mass n) he
  exact ⟨t j,ht j,δ^2/4,by positivity,hj⟩

/-- A legal move at round k records the digit first and the child second.
The intermediate state witnesses the split, but need not be stored. -/
def Legal (b : Bool) (d : Set ℕ) (k s : ℕ) (e : ℕ × ℕ) : Prop :=
  k ≤ e.1 ∧ e.1 ∈ d ∧ A.Live b d e.2 ∧
    ∃ u, A.split s u ∧ A.freeze u b e.1 e.2

theorem legal_exists (h : A.Live b d s) (k : ℕ) : ∃ e, A.Legal b d k s e := by
  obtain ⟨u,hu,δ,hd,hf⟩ := A.split_live h
  obtain ⟨n,hn,t,ht,hg⟩ := BX02 (A.law u b) hd (hf.from_index k)
    (fun _ hx => hx.2.2) (fun i => (A.law i b).mass) (A.freeze u b) (A.partition u b)
  refine ⟨(n,t),hn.1,hn.2.1,⟨δ^2/4,by positivity,?_⟩,u,hu,ht⟩
  exact hg.mono (fun _ hx => ⟨hx.1.2.1,hx.2⟩)

def move (b : Bool) (d : Set ℕ) (k s : ℕ) : ℕ × ℕ :=
  Fusion.selectCode (0,A.root) (A.Legal b d k s)

theorem move_legal (h : A.Live b d s) (k : ℕ) :
    A.Legal b d k s (A.move b d k s) :=
  Fusion.selectCode_spec _ _ (A.legal_exists h k)

def state (b : Bool) (d : Set ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) A.root (fun j s => (A.move b d j s).2) k

def digit (b : Bool) (d : Set ℕ) (k : ℕ) : ℕ :=
  (A.move b d k (A.state b d k)).1

theorem state_live (h : A.Live b d A.root) (k : ℕ) :
    A.Live b d (A.state b d k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (A.move_legal ih k).2.2.1

theorem step (h : A.Live b d A.root) (k : ℕ) :
    k ≤ A.digit b d k ∧ A.digit b d k ∈ d ∧
      ∃ u, A.split (A.state b d k) u ∧ A.freeze u b (A.digit b d k) (A.state b d (k+1)) := by
  have hm := A.move_legal (A.state_live h k) k
  exact ⟨hm.1,hm.2.1,hm.2.2.2⟩

theorem range_spec (h : A.Live b d A.root) :
    (Set.range (A.digit b d)).Infinite ∧ Set.range (A.digit b d) ⊆ d := by
  constructor
  · intro hf
    obtain ⟨k,hk⟩ := hf.bddAbove
    have hu : A.digit b d (k+1) ≤ k := hk ⟨k+1,rfl⟩
    exact Nat.not_succ_le_self k (le_trans (A.step h (k+1)).1 hu)
  · rintro _ ⟨k,rfl⟩
    exact (A.step h k).2.1

end CylinderBoard

variable {Q : Type v} {N : Type w} {P : DigitOrder Q N} {old : Family}

/-- Two geometric inputs, stated without a probability bound or an
infinite monochromatic set. The limit must lie in every retained state,
and one frozen rectangle must force its single specified digit. -/
structure ReadingFusion (P : DigitOrder Q N) (a : N) (p : Q) where
  board : CylinderBoard
  inside : ℕ → Q → Prop
  groundRun : (ℕ → ℕ) → Prop
  limit : ∀ r : ℕ → ℕ, groundRun r → r 0 = board.root →
    (∀ k, ∃ u b n, board.split (r k) u ∧ board.freeze u b n (r (k+1))) →
      ∃ q, P.stronger q p ∧ ∀ k, inside (r k) q
  fixes : ∀ u b n t q, board.freeze u b n t → inside t q → P.bit q a n b

theorem ReadingFusion.solve {a : N} {p : Q} (F : ReadingFusion P a p)
    {d : Set ℕ} {b : Bool} (h : F.board.Live b d F.board.root)
    (hg : F.groundRun (F.board.state b d)) :
    P.solves a p (Set.range (F.board.digit b d)) := by
  obtain ⟨q,hq,hmem⟩ := F.limit (F.board.state b d) hg rfl (by
    intro k
    obtain ⟨u,hu,ht⟩ := (F.board.step h k).2.2
    exact ⟨u,b,F.board.digit b d k,hu,ht⟩)
  refine ⟨q,b,hq,?_⟩
  rintro _ ⟨k,rfl⟩
  obtain ⟨u,_,ht⟩ := (F.board.step h k).2.2
  exact F.fixes _ _ _ _ _ ht (hmem (k+1))

/-- Keep the least-code recursion and the range of its digit projection
in the ground. No closure under arbitrary runs is required. -/
def ProductFusion (P : DigitOrder Q N) (old : Family) : Prop :=
  ∀ a p, ∃ F : ReadingFusion P a p, ∀ d : Set ℕ, old d → ∀ b,
    F.board.Live b d F.board.root →
      F.groundRun (F.board.state b d) ∧ old (Set.range (F.board.digit b d))

theorem BX03 (h : ProductFusion P old) : P.Thinning old := by
  intro a p d hd hi
  obtain ⟨F,hground⟩ := h a p
  obtain ⟨b,hb⟩ := F.board.start hi
  obtain ⟨hg,ho⟩ := hground d hd b hb
  obtain ⟨hs,hsub⟩ := F.board.range_spec hb
  exact ⟨_,ho,hs,hsub,F.solve hb hg⟩

end
end RoyalCourtWOB.ProductModel
