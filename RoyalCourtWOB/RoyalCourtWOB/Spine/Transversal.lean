import RoyalCourtWOB.Spine.Refine
import RoyalCourtWOB.Spine.Routes

/-! A Cantor copy avoiding all prescribed paths between distinct inputs.
This is the closed, functional case of the Mycielski argument. -/
namespace RoyalCourtWOB

set_option autoImplicit false
noncomputable section

namespace Fusion

open FiniteRoute

def boxesAt (R : ℕ → Set Edge) (n : ℕ) (x : Vertex) : Set Vertex :=
  body (frames R n (trunc n x))

def branchMap (R : ℕ → Set Edge) := limitMap (boxesAt R)

variable {R : ℕ → Set Edge}

theorem branch_spec (hc : ∀ m, IsClosed (R m)) (hf : ∀ m, Functional (R m)) :
    Continuous (branchMap R) ∧ ∀ n x, branchMap R x ∈ boxesAt R n x := by
  refine limitMap_spec (boxesAt R) (fun _ _ => body_closed _)
    (fun n x => ⟨_, pad_mem (frames R n (trunc n x)) false⟩) ?_ ?_ ?_
  · intro n x y hy
    have hm := (frames_step hc hf n).1 (trunc (n+1) x) hy
    exact narrow_sub (n+1) (frames R n (trunc n x)) hm
  · intro n x y h
    unfold boxesAt
    rw [(agree_iff n x y).mp h]
  · intro n x u hu v hv
    cases n with
    | zero => exact True.intro
    | succ n =>
      have hs := (frames_step hc hf n).1 (trunc (n+1) x)
      exact narrow_small (n+1) (frames R n (trunc n x)) (hs hu) (hs hv)

theorem avoid_all (hc : ∀ m, IsClosed (R m)) (hf : ∀ m, Functional (R m))
    {x y : Vertex} (hxy : x ≠ y) (m : ℕ) :
    (branchMap R x, branchMap R y) ∉ R m := by
  have hex : ∃ k, x k ≠ y k := by
    by_contra hn
    apply hxy
    funext k
    by_contra h
    exact hn ⟨k,h⟩
  obtain ⟨k,hk⟩ := hex
  let n := max k m
  have hkn : k < n+1 := Nat.lt_succ_of_le (le_max_left k m)
  have hmn : m < n+1 := Nat.lt_succ_of_le (le_max_right k m)
  have hne : trunc (n+1) x ≠ trunc (n+1) y :=
    fun h => hk (congrFun h ⟨k,hkn⟩)
  have hsep := (frames_step hc hf n).2
    (trunc (n+1) x, trunc (n+1) y, ⟨m,hmn⟩) hne
  have hs := (branch_spec hc hf).2
  exact hsep _ (hs (n+1) x) _ (hs (n+1) y)

end Fusion

namespace LayerRoute

def onCopy (A : ℕ → LayerCode) (g : Vertex → Vertex) (n : ℕ) : Set Edge :=
  {e | (g e.1, g e.2) ∈ traceSet A (wordAt n)}

theorem copy_closed {A : ℕ → LayerCode} (hc : ClosedLayers A)
    {g : Vertex → Vertex} (hg : Continuous g) (n : ℕ) :
    IsClosed (onCopy A g n) := by
  have hp : Continuous (fun e : Edge => (g e.1, g e.2)) :=
    (hg.comp continuous_fst).prodMk (hg.comp continuous_snd)
  exact (trace_closed hc (wordAt n)).preimage hp

theorem copy_functional (A : ℕ → LayerCode) {g : Vertex → Vertex}
    (hi : Function.Injective g) (n : ℕ) : Fusion.Functional (onCopy A g n) := by
  intro x y z hy hz
  exact hi (functional A (wordAt n) (g x) (g y) (g z) hy hz)

def subcopy (A : ℕ → LayerCode) (g : Vertex → Vertex) : Vertex → Vertex :=
  g ∘ Fusion.branchMap (onCopy A g)

theorem subcopy_spec {A : ℕ → LayerCode} (hc : ClosedLayers A)
    {g : Vertex → Vertex} (hg : Continuous g) (hi : Function.Injective g) :
    Continuous (subcopy A g) ∧ Function.Injective (subcopy A g) ∧
    Set.range (subcopy A g) ⊆ Set.range g ∧
    ∀ x ∈ Set.range (subcopy A g), ∀ y ∈ Set.range (subcopy A g),
      Joined (fun e => ∃ j, (A j).edge e) x y → x = y := by
  have hc' := copy_closed hc hg
  have hf' := copy_functional A hi
  have hsep : ∀ x y, Joined (fun e => ∃ j, (A j).edge e)
      (subcopy A g x) (subcopy A g y) → x = y := by
    intro x y hj
    by_contra hxy
    obtain ⟨n, hn⟩ := (joined_iff A _ _).mp hj
    exact Fusion.avoid_all hc' hf' hxy n hn
  refine ⟨hg.comp (Fusion.branch_spec hc' hf').1, ?_, ?_, ?_⟩
  · intro x y he
    apply hsep x y
    rw [he]
    exact Joined.start
  · rintro _ ⟨x, rfl⟩
    exact ⟨Fusion.branchMap (onCopy A g) x, rfl⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hj
    exact congrArg (subcopy A g) (hsep x y hj)

end LayerRoute
end
end RoyalCourtWOB
