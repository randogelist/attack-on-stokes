import KTheta6N.Spine.MixedTwoPole

/-!
# Full collision-class 2-by-2 regrouping

The two-by-two minor of the sum of any finite collection of rank-one pole
matrices is regrouped into an ordered double sum of products of weights and
squared alternants.  The valuation theorem applies when all nodes in the
chosen class collide and all weights have a uniform explicit lower bound.
It does not bound mixed quotient minors or the full 6n-by-6n determinant.
Candidate for external Lean and theorem-level audit; no local Lean run.
-/

open Polynomial Finset
open scoped BigOperators
namespace KTheta.DetRegroup
noncomputable section

/-- The ordered form of the two-by-two Cauchy--Binet identity avoids choosing
an order on the index set. It is an exact identity over any commutative ring. -/
theorem double_sum_rank_one_identity {ι R : Type*} [CommRing R]
    (S : Finset ι) (w u v : ι → R) :
    2*((∑ a ∈ S, w a * u a^2)*(∑ a ∈ S, w a * v a^2) -
      (∑ a ∈ S, w a * u a * v a)^2) =
    ∑ a ∈ S, ∑ b ∈ S,
      (w a * w b) * ((u a * v b - u b * v a) *
        (u a * v b - u b * v a)) := by
  let A : ι → R := fun a => w a * u a^2
  let B : ι → R := fun a => w a * v a^2
  let C : ι → R := fun a => w a * u a * v a
  have hAB : (∑ a ∈ S, A a) * (∑ b ∈ S, B b) =
      ∑ a ∈ S, ∑ b ∈ S, A a * B b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  have hBA : (∑ a ∈ S, B a) * (∑ b ∈ S, A b) =
      ∑ a ∈ S, ∑ b ∈ S, B a * A b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  have hCC : (∑ a ∈ S, C a) * (∑ b ∈ S, C b) =
      ∑ a ∈ S, ∑ b ∈ S, C a * C b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  calc
    _ = (∑ a ∈ S, A a) * (∑ b ∈ S, B b) +
        (∑ a ∈ S, B a) * (∑ b ∈ S, A b) -
        2*((∑ a ∈ S, C a)*(∑ b ∈ S, C b)) := by
          dsimp [A, B, C]
          ring
    _ = ∑ a ∈ S, ∑ b ∈ S,
        (A a*B b + B a*A b - 2*C a*C b) := by
          rw [hAB, hBA, hCC]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum, mul_assoc]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          dsimp [A, B, C]
          ring

/-- The finite sum of actual pole matrices belonging to a selected class. -/
def poleClass (n : ℕ) (S : Finset ℕ) :
    Matrix (Fin (6*n)) (Fin (6*n)) ℚ[X] :=
  ∑ a ∈ S, HighRankOne.poleMatrix n a

private theorem poleClass_apply (n : ℕ) (S : Finset ℕ)
    (i j : Fin (6*n)) :
    poleClass n S i j = ∑ a ∈ S,
      HighRankOne.poleWeight n a * HighRankOne.poleVector a i *
        HighRankOne.poleVector a j := by
  classical
  have hsum (s : Finset ℕ) :
      (∑ a ∈ s, HighRankOne.poleMatrix n a) i j =
        ∑ a ∈ s, HighRankOne.poleMatrix n a i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]
  rw [poleClass, hsum]
  simp only [HighRankOne.poleMatrix, Matrix.of_apply]

/-- Exact regrouping of the actual principal 2-by-2 pole-class minor into
both row and column alternants. The pole subset is arbitrary. -/
theorem pole_class_minor_regroup (n : ℕ) (S : Finset ℕ)
    (i j : Fin (6*n)) :
    (2 : ℚ[X]) * MixedTwoPole.minor (poleClass n S) i j i j =
    ∑ a ∈ S, ∑ b ∈ S,
      (HighRankOne.poleWeight n a * HighRankOne.poleWeight n b) *
       ((HighRankOne.poleVector a i * HighRankOne.poleVector b j -
          HighRankOne.poleVector a j * HighRankOne.poleVector b i) *
        (HighRankOne.poleVector a i * HighRankOne.poleVector b j -
          HighRankOne.poleVector a j * HighRankOne.poleVector b i)) := by
  have h := double_sum_rank_one_identity S (HighRankOne.poleWeight n)
    (fun a => HighRankOne.poleVector a i) (fun a => HighRankOne.poleVector a j)
  have hsym : poleClass n S j i = poleClass n S i j := by
    simp only [poleClass_apply]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  unfold MixedTwoPole.minor
  rw [hsym]
  simp only [poleClass_apply, pow_two, ← mul_assoc] at h ⊢
  convert h using 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- Every selected collision class enjoys two powers of p in its actual
principal minor, above its two weight-depth costs. The conclusion is for the
full sum over the class, not an individual row-choice term. -/
theorem collision_class_minor_depth (n p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (S : Finset ℕ) (r : ℚ)
    (hweights : ∀ a ∈ S, Apery.GV p (HighRankOne.poleWeight n a) r)
    (hcollision : ∀ a ∈ S, ∀ b ∈ S,
      Apery.VG p (Family.node b - Family.node a) 1)
    (i j : Fin (6*n)) (hij : i.val ≤ j.val) :
    Apery.GV p (MixedTwoPole.minor (poleClass n S) i j i j) (r+r+2) := by
  have hsum : Apery.GV p
      (∑ a ∈ S, ∑ b ∈ S,
        (HighRankOne.poleWeight n a * HighRankOne.poleWeight n b) *
         ((HighRankOne.poleVector a i * HighRankOne.poleVector b j -
            HighRankOne.poleVector a j * HighRankOne.poleVector b i) *
          (HighRankOne.poleVector a i * HighRankOne.poleVector b j -
            HighRankOne.poleVector a j * HighRankOne.poleVector b i)))
      (r+r+2) := by
    apply Apery.GV.sum
    intro a ha
    apply Apery.GV.sum
    intro b hb
    exact ((hweights a ha).mul (hweights b hb)).mul
      (HighMinorGain.two_minor_product_depth p a b i j i j hij hij
        (hcollision a ha b hb))
  rw [← pole_class_minor_regroup n S i j] at hsum
  have hinv : Apery.VG p ((2 : ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 2 (by norm_num) hp2
  have hc : C ((2 : ℚ)⁻¹) * (2 : ℚ[X]) = 1 := by
    have hC2 : C (2 : ℚ) = (2 : ℚ[X]) := by simp only [map_ofNat]
    rw [← hC2, ← Polynomial.C_mul]
    norm_num
  have he : C ((2 : ℚ)⁻¹) *
      ((2 : ℚ[X]) * MixedTwoPole.minor (poleClass n S) i j i j) =
      MixedTwoPole.minor (poleClass n S) i j i j := by
    rw [← mul_assoc, hc, one_mul]
  have h := Apery.GV.C_mul hinv hsum
  rw [he] at h
  simpa only [zero_add] using h

/-- The ordered Cauchy--Binet identity for arbitrary two row coordinates
and two column coordinates. This is the mixed-minor version needed when a
larger determinant is expanded by subsets. -/
theorem double_sum_rank_one_mixed_identity {ι R : Type*} [CommRing R]
    (S : Finset ι) (w u v x y : ι → R) :
    2*((∑ a ∈ S, w a*u a*x a)*(∑ a ∈ S, w a*v a*y a) -
      (∑ a ∈ S, w a*u a*y a)*(∑ a ∈ S, w a*v a*x a)) =
    ∑ a ∈ S, ∑ b ∈ S,
      (w a*w b) * ((u a*v b-u b*v a)*(x a*y b-x b*y a)) := by
  let A : ι → R := fun a => w a*u a*x a
  let B : ι → R := fun a => w a*v a*y a
  let C : ι → R := fun a => w a*u a*y a
  let D : ι → R := fun a => w a*v a*x a
  have hAB : (∑ a ∈ S, A a)*(∑ b ∈ S, B b) =
      ∑ a ∈ S, ∑ b ∈ S, A a*B b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  have hBA : (∑ a ∈ S, B a)*(∑ b ∈ S, A b) =
      ∑ a ∈ S, ∑ b ∈ S, B a*A b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  have hCD : (∑ a ∈ S, C a)*(∑ b ∈ S, D b) =
      ∑ a ∈ S, ∑ b ∈ S, C a*D b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  have hDC : (∑ a ∈ S, D a)*(∑ b ∈ S, C b) =
      ∑ a ∈ S, ∑ b ∈ S, D a*C b := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum]
  calc
    _ = (∑ a ∈ S, A a)*(∑ b ∈ S, B b) +
        (∑ a ∈ S, B a)*(∑ b ∈ S, A b) -
        (∑ a ∈ S, C a)*(∑ b ∈ S, D b) -
        (∑ a ∈ S, D a)*(∑ b ∈ S, C b) := by
          dsimp [A,B,C,D]
          ring
    _ = ∑ a ∈ S, ∑ b ∈ S,
        (A a*B b + B a*A b - C a*D b - D a*C b) := by
          rw [hAB,hBA,hCD,hDC]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          dsimp [A,B,C,D]
          ring

/-- Exact arbitrary row/column regrouping for the actual sum of all pole
matrices in any selected finite class. -/
theorem pole_class_mixed_minor_regroup (n : ℕ) (S : Finset ℕ)
    (i j k l : Fin (6*n)) :
    (2 : ℚ[X]) * MixedTwoPole.minor (poleClass n S) i j k l =
    ∑ a ∈ S, ∑ b ∈ S,
      (HighRankOne.poleWeight n a * HighRankOne.poleWeight n b) *
       ((HighRankOne.poleVector a i * HighRankOne.poleVector b j -
          HighRankOne.poleVector a j * HighRankOne.poleVector b i) *
        (HighRankOne.poleVector a k * HighRankOne.poleVector b l -
          HighRankOne.poleVector a l * HighRankOne.poleVector b k)) := by
  have h := double_sum_rank_one_mixed_identity S (HighRankOne.poleWeight n)
    (fun a => HighRankOne.poleVector a i) (fun a => HighRankOne.poleVector a j)
    (fun a => HighRankOne.poleVector a k) (fun a => HighRankOne.poleVector a l)
  simp only [MixedTwoPole.minor, poleClass_apply, ← mul_assoc] at h ⊢
  convert h using 1
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- All arbitrary 2-by-2 minors of a finite p-collision class have the
paired depth-two gain, once its actual pole weights obey a uniform bound.
This assertion does not include quotient-background terms. -/
theorem collision_class_mixed_minor_depth (n p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (S : Finset ℕ) (r : ℚ)
    (hweights : ∀ a ∈ S, Apery.GV p (HighRankOne.poleWeight n a) r)
    (hcollision : ∀ a ∈ S, ∀ b ∈ S,
      Apery.VG p (Family.node b - Family.node a) 1)
    (i j k l : Fin (6*n)) (hij : i.val ≤ j.val) (hkl : k.val ≤ l.val) :
    Apery.GV p (MixedTwoPole.minor (poleClass n S) i j k l) (r+r+2) := by
  have hsum : Apery.GV p
      (∑ a ∈ S, ∑ b ∈ S,
        (HighRankOne.poleWeight n a * HighRankOne.poleWeight n b) *
         ((HighRankOne.poleVector a i * HighRankOne.poleVector b j -
            HighRankOne.poleVector a j * HighRankOne.poleVector b i) *
          (HighRankOne.poleVector a k * HighRankOne.poleVector b l -
            HighRankOne.poleVector a l * HighRankOne.poleVector b k)))
      (r+r+2) := by
    apply Apery.GV.sum
    intro a ha
    apply Apery.GV.sum
    intro b hb
    exact ((hweights a ha).mul (hweights b hb)).mul
      (HighMinorGain.two_minor_product_depth p a b i j k l hij hkl
        (hcollision a ha b hb))
  rw [← pole_class_mixed_minor_regroup n S i j k l] at hsum
  have hinv : Apery.VG p ((2 : ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 2 (by norm_num) hp2
  have hc : C ((2 : ℚ)⁻¹) * (2 : ℚ[X]) = 1 := by
    have hC2 : C (2 : ℚ) = (2 : ℚ[X]) := by simp only [map_ofNat]
    rw [← hC2, ← Polynomial.C_mul]
    norm_num
  have he : C ((2 : ℚ)⁻¹) *
      ((2 : ℚ[X]) * MixedTwoPole.minor (poleClass n S) i j k l) =
      MixedTwoPole.minor (poleClass n S) i j k l := by
    rw [← mul_assoc, hc, one_mul]
  have h := Apery.GV.C_mul hinv hsum
  rw [he] at h
  simpa only [zero_add] using h

end
end KTheta.DetRegroup
