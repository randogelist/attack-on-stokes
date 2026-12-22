import RRHerglotzFrontier.Spine.E09DyadicCompression

set_option autoImplicit false
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open MeasureTheory Filter
open scoped BigOperators

def normal (L : Input) (m : ℕ) (r s : Node L m) : ℚ :=
  ∑ i : Fin m, W L m i r * W L m i s

def tau (m : ℕ) : ℚ := 27 / (50 * (m : ℚ)^2)

/-- T = P B P + τP. No inverse in this definition. -/
def testMatrix (L : Input) (m : ℕ) (r s : Node L m) : ℚ :=
  (∑ j : Node L m, ∑ k : Node L m,
    normal L m r j * smallB L m j k * normal L m k s) + tau m * normal L m r s

def score (L : Input) (m : ℕ) (v : Node L m → ℚ) : ℚ :=
  ∑ i, ∑ j, v i * testMatrix L m i j * v j

def Check (L : Input) (m : ℕ) : Prop :=
  ∀ v : Node L m → ℚ, v ≠ 0 → 0 < score L m v

def liftVec (L : Input) (m : ℕ) (v : Node L m → ℚ) (i : Fin m) : ℚ :=
  ∑ r : Node L m, W L m i r * v r

def certEnergy (L : Input) (m : ℕ) (v : Fin m → ℚ) : ℚ :=
  (∑ i, ∑ j, v i * reconstructed L m i j * v j) + tau m * ∑ i, (v i)^2

/-- C19 and BX34. Success certifies smaller eligible sizes.
    Failure gives one integer vector for every M ≥ 2m. -/
def E10 : Prop :=
  ∀ (L : Input) (m : ℕ), eligible L m →
    (∀ z : Node L m → ℚ, score L m z = certEnergy L m (liftVec L m z)) ∧
    (∀ M : ℕ, 2*m ≤ M → Pass L.code M → Check L m) ∧
    (Check L m → ∀ n : ℕ, eligible L n → n ≤ m →
      Pass L.code n ∧ ∀ x : Fin n → ℝ,
        normSq x / (50*(n : ℝ)^2) ≤ quad (realGrid L.code n) n x) ∧
    (∀ z : Node L m → ℚ, z ≠ 0 → score L m z ≤ 0 →
      ∃ (D : ℕ) (u : Fin m → ℤ), 0 < D ∧ Mixed u ∧
        (∀ i, (u i : ℚ) = (D : ℚ) * liftVec L m z i) ∧
        ∀ M : ℕ, 2*m ≤ M →
          extendedScore L.code u M ≤
            -(9 : ℚ) * (∑ i, (u i : ℚ)^2) / (400*(m : ℚ)^2) ∧ ¬ Pass L.code M)

theorem pass_twice_implies_through (h : E10) (L : Input) (m : ℕ)
    (he : eligible L m) (hp : Pass L.code (2*m)) :
    ∀ n : ℕ, eligible L n → n ≤ m → Pass L.code n := by
  have hc : Check L m := (h L m he).2.1 (2*m) le_rfl hp
  intro n hn hnm
  exact ((h L m he).2.2.1 hc n hn hnm).1

def LateCheck (L : Input) : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ eligible L m ∧ Check L m

theorem late_iff_lateCheck (h : E10) (L : Input) : Late L ↔ LateCheck L := by
  constructor
  · intro hl B
    let m := max B (max 2 L.d)
    have hm : eligible L m := le_max_right _ _
    obtain ⟨M, hM, hp⟩ := hl (2*m)
    exact ⟨m, le_max_left _ _, hm, (h L m hm).2.1 M hM hp⟩
  · intro hc B
    obtain ⟨m, hm, he, ht⟩ := hc B
    exact ⟨m, hm, ((h L m he).2.2.1 ht m he le_rfl).1⟩

end URHConditional.RRHerglotzFrontier
end
