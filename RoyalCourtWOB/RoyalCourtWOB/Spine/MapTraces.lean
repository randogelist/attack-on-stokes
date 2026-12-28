import RoyalCourtWOB.Spine.SectionBits
import RoyalCourtWOB.Spine.SeedCatalog

/-! A trace of the paired endpoint maps on a fixed enumeration of
eventually-zero inputs suffices for both directed graph codes. -/
namespace RoyalCourtWOB.TreeBook

open Codes Fusion FiniteRoute
set_option autoImplicit false
noncomputable section

universe u

theorem packed_continuous {f g : Vertex → Vertex} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => pairVertex (f x) (g x)) := by
  apply continuous_pi
  intro n
  by_cases hn : n % 2 = 0
  · simpa only [pairVertex, if_pos hn, Function.comp_def] using (continuous_apply (n / 2)).comp hf
  · simpa only [pairVertex, if_neg hn, Function.comp_def] using (continuous_apply (n / 2)).comp hg

theorem repack (v : Vertex) : pairVertex (unpackEdge v).1 (unpackEdge v).2 = v := by
  funext n
  change (if n % 2 = 0 then v (2*(n / 2)) else v (2*(n / 2)+1)) = v n
  split <;> congr 1 <;> omega

variable {ι : Type u} [LinearOrder ι] (B : TreeBook ι)

def mapSamples (i : ι) (b : Bool) (m : ℕ) :=
  pairVertex (seedAt m) (B.imageAt i b (seedAt m))

theorem map_from_samples (i : ι) (b : Bool) :
    B.mapCode i b = seedDigits (B.mapSamples i b) := by
  ext n
  let f := fun y => pairVertex y (B.imageAt i b y)
  have hc : Continuous f := packed_continuous continuous_id (B.image_embedding i b).1
  constructor
  · rintro ⟨c,hc₀,v,hv,hc₁⟩
    let x := (unpackEdge v).1
    have hfx : f x = v := by
      change B.imageAt i b (unpackEdge v).1 = (unpackEdge v).2 at hv
      unfold f x
      rw [hv,repack]
    have ho := (agree_clopen c.1 v).isOpen.preimage hc
    obtain ⟨m,hm⟩ := seed_hits_open (x := x) ho (PathTest.agree_of_eq c.1 v _ hfx.symm)
    exact ⟨m,c,hc₀,(show c.2 = trunc c.1 v from hc₁).trans
      ((agree_iff c.1 v (f (seedAt m))).mp hm)⟩
  · rintro ⟨m,c,hc₀,hc₁⟩
    refine ⟨c,hc₀,B.mapSamples i b m,?_,hc₁⟩
    simp [mapSamples,graphBody,unpack_pair]

/-- Equality of old and current paired outputs is only needed on this
countable sequence. All later decoding can use the earlier code. -/
theorem decode_from_trace (i : ι) (b : Bool) (tr : ℕ → Vertex)
    (ht : ∀ m, tr m = B.imageAt i b (seedAt m)) (z : Vertex) :
    let k := seedDigits (fun m => pairVertex (seedAt m) (tr m))
    decodedBits k false z = vertexCode (B.imageAt i b z) ∧
    decodedBits k true (B.imageAt i b z) = vertexCode z := by
  have he : (fun m => pairVertex (seedAt m) (tr m)) = B.mapSamples i b := by
    funext m
    rw [ht, mapSamples]
  dsimp only
  rw [he,← B.map_from_samples]
  exact B.decode_both i b z

end
end RoyalCourtWOB.TreeBook
