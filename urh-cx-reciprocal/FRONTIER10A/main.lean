import FRONTIER10A.Spine.Arithmetic
import FRONTIER10A.Spine.Support
import FRONTIER10A.Spine.Schur
import FRONTIER10A.Spine.Word
import FRONTIER10A.Spine.Moments
import FRONTIER10A.Spine.Compatibility
import FRONTIER10A.Spine.Witnesses

/-! FRONTIER10A. Public endpoints for the ten finite constructions.
The last three results accept cofinal fits or an explicit producer.
No producer and no unconditional registry claim is postulated. -/
set_option autoImplicit false
namespace URHConditional.FRONTIER10A

open S01Core

theorem E01 {R : Type*} [CommRing R] (d : ℕ) (c u : ℕ → R) :
    C01.EulerLaw d c u ↔ u = C01.tau d c :=
  C01.main d c u

theorem E02 (f : ℤ → ℤ) (N : ℕ) :
    C02.integrated (C02.rootCount f) (N+1) / C02.integrated (C02.rootCount f) N =
      C02.level (C02.rootCount f) N ∧
    Real.log (C02.integrated (C02.rootCount f) N : ℝ) =
      ∑ j ∈ Finset.range N, ∑ p ∈ C02.primesBelow (j+1),
        (C02.rootCount f p : ℝ) * Real.log (p : ℝ) :=
  C02.main f N

theorem E03 (w : ℕ → ℤ) (c : ℤ) (hc : 0 ≤ c) (i l : ℕ)
    (hz : ∀ j < l, w (i + j + 1) = 0) :
    (∑ j ∈ Finset.range l, |C03.running w c (i + j + 1)|) =
      C03.gapArea (C03.running w c i) c l :=
  C03.main w c hc i l hz

theorem E04 (S : Finset ℕ) (v : ℕ → ℝ) (u : ℝ) (L : ℕ) :
    ‖C04.reflected S v ((u : ℂ) * Complex.I)‖ = ‖C04.F S v ((u : ℂ) * Complex.I)‖ ∧
    ‖C04.J S (5/2)‖ * (C04.cost S : ℝ) = 1 ∧
    C04.accepts ((Finset.range (L+1)).image (fun k => L+k)) = true :=
  ⟨C04.reflection S v u, C04.real_axis S, C04.dyadic_accepts L⟩

theorem E05 (c : Code) (m N L : ℕ) (hR : (C05.R c m N L).PosDef) :
    (C05.short c m N L).PosSemidef ↔ (C05.T c m N L).PosSemidef :=
  C05.main c m N L hR

theorem E06 {m : ℕ} {G : C06.Mat m} {a b u v : C06.Vec m}
    (h : C06.Solves G a b u v) (hp : C06.StrictQ G) (hu : u ≠ 0) (t : ℚ) :
    (C06.update G a b t).det = G.det * C06.disc (C06.ev a u) (C06.ev b v) (C06.ev a v) t ∧
    (C06.StrictQ (C06.update G a b t) ↔
      0 < 1 + C06.ev a v * t ∧ 0 < C06.disc (C06.ev a u) (C06.ev b v) (C06.ev a v) t) :=
  ⟨C06.determinant h t, C06.main h hp hu t⟩

theorem E07 {k m : ℕ} (c : Code) (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ)
    (hd : ∀ i : Fin k, C07.s c m i + c.bias ≠ 0) (hv : C07.Solves c m p v)
    (gap : C07.delta c m v p < C07.gram v ^ 2 - C07.gram v) :
    ∃ j < p, form c m (C07.z c h v j) < 0 ∧
      form c m (C07.liftInt (C07.clearDen (C07.z c h v j))) < 0 ∧ ¬ Pass c m :=
  C07.main c h p v hd hv gap

theorem E08 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r : K} (hn : 0 < n) (hr : 1 < r) {i j : ℕ}
    (hi : C08.lag r n i ≠ 0) (hj : C08.lag r n j ≠ 0) :
    i ≤ j + 1 ∧ j ≤ i + 1 :=
  C08.main hn hr hi hj

theorem E09 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (h : ℕ → K) :
    (∀ n, (∑ k ∈ Finset.range (n+1), |C09.weight h n k|) = h 0 + 2 * C09.deficit h n) ∧
    Monotone (C09.deficit h) ∧
    ((∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ C09.deficit h n = 0) ↔
      ∀ n k : ℕ, k ≤ n → 0 ≤ C09.weight h n k) :=
  ⟨C09.variation h, C09.increasing h, C09.main h⟩

theorem E10 {c : Code} {m : ℕ} {xs : List Atom} (h : check c m xs = true) :
    Pass c m ∧ ∀ v : Fin m → ℚ,
      7 / (11 * (m : ℚ)^2) * (∑ i : Fin m, (v i)^2) ≤ form c m v :=
  C10.main h

theorem partA_of_cofinalFit {C : ℕ → Code} (h : CofinalFit C) : PartA C := by
  intro r M
  obtain ⟨m, hm, xs, hfit⟩ := h r M
  exact ⟨m, hm, pass_of_fit hfit⟩

theorem partA_of_producer {C : ℕ → Code} (p : Producer C) : PartA C :=
  partA_of_cofinalFit p.cofinal

theorem stageOne_of_cofinalFit {F : TheEndOfRH.RHFamilyData}
    (P : Registry.Providers F) (h : CofinalFit (Registry.full P)) :
    StageOne.Goal P :=
  partA_of_cofinalFit h

end URHConditional.FRONTIER10A

#print axioms URHConditional.FRONTIER10A.E01
#print axioms URHConditional.FRONTIER10A.E02
#print axioms URHConditional.FRONTIER10A.E03
#print axioms URHConditional.FRONTIER10A.E04
#print axioms URHConditional.FRONTIER10A.E05
#print axioms URHConditional.FRONTIER10A.E06
#print axioms URHConditional.FRONTIER10A.E07
#print axioms URHConditional.FRONTIER10A.E08
#print axioms URHConditional.FRONTIER10A.E09
#print axioms URHConditional.FRONTIER10A.E10
#print axioms URHConditional.FRONTIER10A.C04.support_margin
#print axioms URHConditional.FRONTIER10A.C05.pass_of_short
#print axioms URHConditional.FRONTIER10A.C06.signed_word_test
#print axioms URHConditional.FRONTIER10A.C07.firstVector_spec
#print axioms URHConditional.FRONTIER10A.C08.mixed_eq
#print axioms URHConditional.FRONTIER10A.C09.approximate
#print axioms URHConditional.FRONTIER10A.C10.dualCheck_sound
#print axioms URHConditional.FRONTIER10A.C10.ordinary_prefix_margin
#print axioms URHConditional.FRONTIER10A.C10.excludes_of_hit
#print axioms URHConditional.FRONTIER10A.C10.zeta_hit_excludes_stageOne
#print axioms URHConditional.FRONTIER10A.checkTight_iff
#print axioms URHConditional.FRONTIER10A.pass_all_of_checkTight
#print axioms URHConditional.FRONTIER10A.prefix_of_checked_words
#print axioms URHConditional.FRONTIER10A.pass_through
#print axioms URHConditional.FRONTIER10A.partA_of_cofinalFit
#print axioms URHConditional.FRONTIER10A.partA_of_producer
#print axioms URHConditional.FRONTIER10A.stageOne_of_cofinalFit
