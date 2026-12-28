import RiemannWetzel.Spine.Tail
import RiemannWetzel.Spine.Choices
import RiemannWetzel.Spine.Mask

/-!
BX08. Replace exactly the selected monic factors. The entire complementary
product and the original denominator are independent of the replacement.
-/
noncomputable section
namespace RiemannWetzel.Spectrum
open Set Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1500000

def monicPart (b : Config) (B : Finset ℕ) : ℝ[X] :=
  ∏ i ∈ B, (X + C (b i))

def blockBase (D : Spectrum) (b : Config) (B : Finset ℕ) : Fn := fun s =>
  (xi half * ∏' i : ↥((↑B : Set ℕ)ᶜ), D.factor b s i) / ∏ i ∈ B, (D.den i : ℂ)

def atSquare (P : ℝ[X]) (s : ℂ) : ℂ :=
  (P.map Complex.ofRealHom).eval ((s-half)^2)

variable {D : Spectrum} {b c : Config} {B : Finset ℕ} {U : Set ℝ}

theorem blockBase_entire (hb : D.Box b) (B : Finset ℕ) :
    Differentiable ℂ (D.blockBase b B) :=
  ((differentiable_const _).mul (subproduct_entire hb (↑B : Set ℕ)ᶜ)).div_const _

theorem separate (hb : D.Box b) (B : Finset ℕ) (s : ℂ) :
    D.curve b s = D.blockBase b B s * atSquare (monicPart b B) s := by
  rw [extract_block hb B, blockBase, atSquare, monicPart, Polynomial.map_prod, eval_prod]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Complex.ofRealHom_eq_coe, eval_add, eval_X, eval_C, factor]
  rw [Finset.prod_div_distrib]
  ring

theorem same_blockBase (D : Spectrum) (h : ∀ i, i ∉ B → c i = b i) :
    D.blockBase c B = D.blockBase b B := by
  funext s
  have he : (fun i : ↥((↑B : Set ℕ)ᶜ) => D.factor c s i) =
      fun i : ↥((↑B : Set ℕ)ᶜ) => D.factor b s i := by
    funext i
    rw [factor, factor, h i i.property]
  unfold blockBase
  rw [he]

/-- The mask times the affine direction is the exact change, globally in s. -/
theorem mask_response (hb : D.Box b) (hc : D.Box c)
    (hfix : ∀ i, i ∉ B → c i = b i) {V : ℝ[X]} {t : ℝ × ℝ}
    (hadj : monicPart c B = monicPart b B + V * (C t.1 + C t.2 * X)) (s : ℂ) :
    D.curve c s - D.curve b s =
      D.blockBase b B s * atSquare V s * ((t.1 : ℂ) + (t.2 : ℂ) * (s-half)^2) := by
  rw [separate hc B, separate hb B, D.same_blockBase hfix, hadj]
  simp only [atSquare, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, Complex.ofRealHom_eq_coe, eval_add, eval_mul, eval_C, eval_X]
  ring

/-- Turn roots of the perturbed real polynomial into a configuration.
Every unselected index keeps its original value. -/
theorem replace_roots (hb : D.allowed U b) (P : RootBlock) (slot : Fin P.size → ℕ)
    (hi : Function.Injective slot)
    (hbase : P.base = monicPart b (Finset.univ.image slot))
    (hroom : ∀ i, ∀ x ∈ Ioo (P.lo i) (P.hi i), D.canMove U (slot i) (-x))
    {t : ℝ × ℝ} {r : Fin P.size → ℝ} (hr : P.Factors t r) :
    ∃ c : Config, D.allowed U c ∧
      (∀ j, j ∉ Set.range slot → c j = b j) ∧ (∀ i, c (slot i) = -r i) ∧
      ∀ s, D.curve c s - D.curve b s =
        D.blockBase b (Finset.univ.image slot) s * atSquare P.mask s *
          ((t.1 : ℂ) + (t.2 : ℂ) * (s-half)^2) := by
  classical
  let c : Config := fun j => if h : ∃ i, slot i = j then -r h.choose else b j
  have hslot (i : Fin P.size) : c (slot i) = -r i := by
    have hh : ∃ k, slot k = slot i := ⟨i,rfl⟩
    dsimp only [c]
    rw [dif_pos hh, hi hh.choose_spec]
  have hfix (j : ℕ) (hj : j ∉ Set.range slot) : c j = b j := by
    dsimp only [c]
    exact dif_neg hj
  have hc : D.allowed U c := by
    intro j
    by_cases hj : j ∈ Set.range slot
    · obtain ⟨i,rfl⟩ := hj
      rw [hslot]
      exact hroom i _ (hr.1 i)
    · rw [hfix j hj]
      exact hb j
  refine ⟨c,hc,hfix,hslot,?_⟩
  have he : monicPart c (Finset.univ.image slot) = P.adjust t := by
    rw [hr.2, monicPart, Finset.prod_image hi.injOn]
    exact Finset.prod_congr rfl fun i _ => by rw [hslot, _root_.map_neg, sub_eq_add_neg]
  unfold RootBlock.adjust at he
  rw [hbase] at he
  refine mask_response (allowed_box hb) (allowed_box hc) ?_ he
  intro i hi'
  apply hfix
  rintro ⟨j,rfl⟩
  exact hi' (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

/-- The perturbation is defined on the entire plane even before its
finite numerator splits into real linear factors. -/
def perturbed (D : Spectrum) (b : Config) (B : Finset ℕ) (V : ℝ[X])
    (t : ℝ × ℝ) : Fn := fun s => D.curve b s +
      D.blockBase b B s * atSquare V s * ((t.1 : ℂ) + (t.2 : ℂ) * (s-half)^2)

def task (e : ℕ → ℂ) (j : ℕ) (f : Fn) : ℂ :=
  iteratedDeriv (Nat.unpair j).2 f (e (Nat.unpair j).1)

/-- Local analytic data still to be constructed. There is no rational
target, infinite completion, or modified configuration in these fields. -/
structure JetMask (D : Spectrum) (U : Set ℝ) (e : ℕ → ℂ) (n N : ℕ) (b : Config) where
  P : RootBlock
  slot : Fin P.size → ℕ
  inj : Function.Injective slot
  last : ℕ
  fresh : ∀ i, N < slot i
  bounded : ∀ i, slot i ≤ last
  base : P.base = monicPart b (Finset.univ.image slot)
  room : ∀ i, ∀ x ∈ Ioo (P.lo i) (P.hi i), D.canMove U (slot i) (-x)
  slope : ℂ
  direction : AdmissibleDirections (jetAt D.curve e n b) slope
    ((e (Nat.unpair n).1 - half)^2)
  old : ∀ t j, j < n →
    task e j (D.perturbed b (Finset.univ.image slot) P.mask t) = jetAt D.curve e j b
  nextJet : ∀ t, task e n (D.perturbed b (Finset.univ.image slot) P.mask t) =
    jetAt D.curve e n b + slope * ((t.1 : ℂ) + (t.2 : ℂ) * (e (Nat.unpair n).1 - half)^2)

def HasMasks (D : Spectrum) (U : Set ℝ) : Prop :=
  ∀ (e : ℕ → ℂ) (n N : ℕ) (b : Config), D.allowed U b →
    (∀ j < n, Gaussian (jetAt D.curve e j b)) →
    Gaussian (jetAt D.curve e n b) ∨ Nonempty (D.JetMask U e n N b)

theorem localBlock_of_masks (hm : D.HasMasks U) : LocalBlock (D.allowed U) D.curve := by
  intro e n N b hb hprev
  rcases hm e n N b hb hprev with h | hw
  · exact Or.inl h
  let W : D.JetMask U e n N b := Classical.choice hw
  right
  refine ⟨⟨W.P, W.slot, W.inj, W.last, W.fresh, W.bounded, W.slope,
    (e (Nat.unpair n).1 - half)^2, W.direction, ?_⟩⟩
  intro t r hr
  obtain ⟨c,hc,hfix,hslot,he⟩ := replace_roots hb W.P W.slot W.inj W.base W.room hr
  have hfn : D.curve c = D.perturbed b (Finset.univ.image W.slot) W.P.mask t := by
    funext s
    unfold perturbed
    rw [← he s]
    abel
  refine ⟨c,hc,hfix,hslot,?_,?_⟩
  · intro j hj
    change task e j (D.curve c) = _
    rw [hfn]
    exact W.old t j hj
  · change task e n (D.curve c) = _
    rw [hfn]
    exact W.nextJet t

end RiemannWetzel.Spectrum
end
