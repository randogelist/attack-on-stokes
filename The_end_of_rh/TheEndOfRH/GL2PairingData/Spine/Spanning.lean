import TheEndOfRH.GL2PairingData.Spine.Signs
import TheEndOfRH.GL2PairingData.Spine.Marginal

/-! A finite set of degree-one places detecting all nontrivial twists. -/
set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement

variable {V : Type*} {d : ℕ} (R : Places V) (S : Signs V d) (t : V × ℕ → ℝ)

def Witness : Prop :=
  ∃ B : Finset V, B.Nonempty ∧ B.card ≤ max 1 d ∧
    (∀ v ∈ B, (R.q v).Prime ∧ InJ (t (v, 0))) ∧
    (∀ c : Finset (Fin d), c.Nonempty → ∃ v ∈ B, S.twist c (v, 0) = -1)

/-- For each coordinate choose a place with that sign alone negative.
If there are no coordinates, one arbitrary admissible place suffices. -/
theorem spanning (h : ∀ p : Pattern d, ∃ v, (R.q v).Prime ∧ InJ (t (v, 0)) ∧
    S.atPrime v = p) : Witness R S t := by
  classical
  by_cases hd : d = 0
  · subst d
    obtain ⟨v, hq, ht, _⟩ := h (fun _ => false)
    refine ⟨{v}, Finset.singleton_nonempty v, by simp, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton] at hw
      subst w
      exact ⟨hq, ht⟩
    · intro c hc
      obtain ⟨j, _⟩ := hc
      exact Fin.elim0 j
  let p : Fin d → Pattern d := fun j k => if k = j then true else false
  let v : Fin d → V := fun j => Classical.choose (h (p j))
  have hv (j : Fin d) : (R.q (v j)).Prime ∧ InJ (t (v j, 0)) ∧ S.atPrime (v j) = p j :=
    Classical.choose_spec (h (p j))
  have hmem (j : Fin d) : v j ∈ Finset.univ.image v :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  let j₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  refine ⟨Finset.univ.image v, ⟨v j₀, hmem j₀⟩, ?_, ?_, ?_⟩
  · calc
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
      _ ≤ max 1 d := le_max_right _ _
  · intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(hv j).1, (hv j).2.1⟩
  · intro c hc
    obtain ⟨j, hj⟩ := hc
    refine ⟨v j, hmem j, ?_⟩
    have hs := (hv j).2.2
    rw [Signs.twist, Finset.prod_eq_single_of_mem j hj]
    · simp [Signs.atRow, hs, p, bit]
    · intro k _ hkj
      simp [Signs.atRow, hs, p, bit, hkj]

end GL2PairingData
end
