import RoyalCourtWOB.Spine.SampleHull

/-!
For a closed relation with a nonempty singleton section, each output
bit has a finite certificate. Width d uses the 2d-bit cylinders that
meet the closed relation. A pruned cylinder code is essential here.
-/
namespace RoyalCourtWOB.TreeBook

open Codes Fusion FiniteRoute
set_option autoImplicit false
noncomputable section

def coord (b : Bool) (z : Vertex) : Vertex := PathTest.pin b (unpackEdge z)

theorem coord_continuous (b : Bool) : Continuous (coord b) := by
  cases b
  · exact unpack_continuous.fst
  · exact unpack_continuous.snd

theorem coord_trunc (b : Bool) (d : ℕ) {z v : Vertex}
    (h : trunc (2*d) z = trunc (2*d) v) :
    trunc d (coord b z) = trunc d (coord b v) := by
  funext j
  have hj := j.isLt
  cases b
  · exact congrFun h ⟨2*j.val,by omega⟩
  · exact congrFun h ⟨2*j.val+1,by omega⟩

def certificate (k : Set ℕ) (b : Bool) (x : Vertex) (j : ℕ) (bit : Bool) : Prop :=
  ∃ d : ℕ, j < d ∧ ∀ u : Word (2*d),
    Encodable.encode (⟨2*d,u⟩ : Cell) ∈ k →
    trunc d (coord b (pad ⟨2*d,u⟩ false)) = trunc d x →
    coord (!b) (pad ⟨2*d,u⟩ false) j = bit

def SingleSection (K : Set Vertex) (b : Bool) (x y : Vertex) : Prop :=
  (∃ z ∈ K, coord b z = x) ∧ ∀ z ∈ K, coord b z = x → coord (!b) z = y

theorem cert_sound {K : Set Vertex} {b : Bool} {x y : Vertex}
    (hs : SingleSection K b x y) {j : ℕ} {bit : Bool}
    (h : certificate (cylinderCode K) b x j bit) : y j = bit := by
  obtain ⟨z,hz,hx⟩ := hs.1
  obtain ⟨d,hj,hc⟩ := h
  let c := stem (2*d) z
  have hm : Encodable.encode c ∈ cylinderCode K :=
    (mem_cylinderCode K c).mpr ⟨z,hz,rfl⟩
  have ht : trunc (2*d) z = trunc (2*d) (pad c false) := pad_mem c false
  have he : trunc d (coord b (pad c false)) = trunc d x :=
    (coord_trunc b d ht).symm.trans (congrArg (trunc d) hx)
  rw [← hs.2 z hz hx]
  exact (congrFun (coord_trunc (!b) d ht) ⟨j,hj⟩).trans (hc (trunc (2*d) z) hm he)

theorem cert_complete {K : Set Vertex} {b : Bool} {x y : Vertex}
    (hk : IsClosed K) (hs : SingleSection K b x y) (j : ℕ) :
    certificate (cylinderCode K) b x j (y j) := by
  let bad := K ∩ {z | coord (!b) z j ≠ y j}
  have hb : IsClosed bad := hk.inter
    ((isClopen_discrete {a : Bool | a ≠ y j}).isClosed.preimage
      ((continuous_apply j).comp (coord_continuous (!b))))
  let D := coord b '' bad
  have hd : IsClosed D := (hb.isCompact.image (coord_continuous b)).isClosed
  have hx : x ∉ D := by
    rintro ⟨z,⟨hz,hn⟩,he⟩
    exact hn (congrFun (hs.2 z hz he) j)
  have avoid : ∃ c, x ∈ body c ∧ body c ⊆ Dᶜ := by
    by_contra hn
    apply hx
    apply (closed_recovery hd x).mpr
    intro c hx'
    apply (mem_cylinderCode D c).mpr
    by_contra hnone
    exact hn ⟨c,hx',fun v hv hD => hnone ⟨v,hD,hv⟩⟩
  obtain ⟨c,hc₀,hc⟩ := avoid
  let d := max (j+1) c.1
  have hj : j < d := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)
  have hcd : c.1 ≤ d := le_max_right _ _
  refine ⟨d,hj,?_⟩
  intro u hu he
  let a : Cell := ⟨2*d,u⟩
  obtain ⟨z,hz,hm⟩ := (mem_cylinderCode K a).mp hu
  have ht : trunc (2*d) z = trunc (2*d) (pad a false) :=
    (show u = trunc (2*d) z from hm).symm.trans (pad_mem a false)
  have hag : PathTest.agree d x (coord b z) :=
    (agree_iff d _ _).mpr ((coord_trunc b d ht).trans he).symm
  have hsub : coord b z ∈ body c := by
    exact stem_sub hc₀ hcd ((stem_mem x d _).mpr hag)
  have hy : coord (!b) z j = y j := by
    by_contra hn
    exact hc hsub ⟨z,⟨hz,hn⟩,rfl⟩
  exact (congrFun (coord_trunc (!b) d ht) ⟨j,hj⟩).symm.trans hy

def decodedBits (k : Set ℕ) (b : Bool) (x : Vertex) : Set ℕ :=
  {j | certificate k b x j true}

theorem decoded_eq {K : Set Vertex} {b : Bool} {x y : Vertex}
    (hk : IsClosed K) (hs : SingleSection K b x y) :
    decodedBits (cylinderCode K) b x = vertexCode y := by
  ext j
  change certificate (cylinderCode K) b x j true ↔ y j = true
  constructor
  · exact cert_sound hs
  · intro h
    have hc := cert_complete hk hs j
    rw [h] at hc
    exact hc

universe u
variable {ι : Type u} [LinearOrder ι] (B : TreeBook ι)

theorem forward_section (i : ι) (b : Bool) (z : Vertex) :
    SingleSection (B.graphBody i b) false z (B.imageAt i b z) := by
  constructor
  · exact ⟨pairVertex z (B.imageAt i b z),
      by simp [graphBody,unpack_pair],by simp [coord,unpack_pair,PathTest.pin]⟩
  · intro w hw he
    change (unpackEdge w).1 = z at he
    change (unpackEdge w).2 = B.imageAt i b z
    rw [← he]
    exact (show B.imageAt i b (unpackEdge w).1 = (unpackEdge w).2 from hw).symm

theorem reverse_section (i : ι) (b : Bool) (z : Vertex) :
    SingleSection (B.graphBody i b) true (B.imageAt i b z) z := by
  constructor
  · exact ⟨pairVertex z (B.imageAt i b z),
      by simp [graphBody,unpack_pair],by simp [coord,unpack_pair,PathTest.pin]⟩
  · intro w hw he
    exact (B.image_embedding i b).2
      ((show B.imageAt i b (unpackEdge w).1 = (unpackEdge w).2 from hw).trans he)

theorem decode_both (i : ι) (b : Bool) (z : Vertex) :
    decodedBits (B.mapCode i b) false z = vertexCode (B.imageAt i b z) ∧
    decodedBits (B.mapCode i b) true (B.imageAt i b z) = vertexCode z :=
  ⟨decoded_eq (B.graphBody_closed i b) (B.forward_section i b z),
    decoded_eq (B.graphBody_closed i b) (B.reverse_section i b z)⟩

def BitClosed (M : Z → Prop) : Prop :=
  ∀ k, M (realCode k) → ∀ b x, M (realObject x) → M (realCode (decodedBits k b x))

theorem recover_from_bits (i : ι) (b : Bool) (z : Vertex) {M : Z → Prop}
    (h : BitClosed M) (hc : M (realCode (B.mapCode i b))) :
    M (realObject z) ↔ M (realObject (B.imageAt i b z)) := by
  obtain ⟨h₁,h₂⟩ := B.decode_both i b z
  constructor
  · intro hz
    have hm := h _ hc false z hz
    rw [h₁] at hm
    exact hm
  · intro hy
    have hm := h _ hc true (B.imageAt i b z) hy
    rw [h₂] at hm
    exact hm

theorem sample_hull_bits {a z y : Vertex} (hg : (B.sampleStage a z).generic y)
    (world : (Z → Prop) → Prop) (solve : ∀ M, world M → BitClosed M)
    (old : ∀ M, world M → ∀ i b, M (realCode (B.mapCode i b))) :
    worldHull world z = worldHull world y := by
  obtain ⟨i,b,rfl⟩ := hg
  funext t
  apply propext
  constructor
  · intro ht M hm hy
    exact ht M hm ((B.recover_from_bits i b z (solve M hm) (old M hm i b)).mpr hy)
  · intro ht M hm hz
    exact ht M hm ((B.recover_from_bits i b z (solve M hm) (old M hm i b)).mp hz)

end
end RoyalCourtWOB.TreeBook
