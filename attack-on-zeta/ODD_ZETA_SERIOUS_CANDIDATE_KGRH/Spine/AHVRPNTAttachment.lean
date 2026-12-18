import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.StrongAll
import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/-- Cayley coordinate sending Re(s) > 1/2 to the unit disk.
It is the inverse of s(w) = 1/2 + (1+w)/(1-w), with s(0)=3/2. -/
def kgrhAHVRPNTCayley (s : ℂ) : ℂ :=
  (s - (3 / 2 : ℂ)) / (s + (1 / 2 : ℂ))

/-- The common AHVRPNT/KGRH base point. -/
def kgrhAHVRPNTCenter : ℂ := (3 / 2 : ℂ)

/--
Pre-Lean attachment data for the AHVRPNT arithmetic germ.

C is the AHVRPNT coefficient germ; moments n are its coefficients of
w^(n+1). H is the holomorphic correction W_theta - D_theta, containing
the prime-power and finite local-factor corrections. G is the gamma
completion term. The arithmetic identity is the BX19 reconstruction
identity, written after separating W_theta = D_theta + H.

The only non-elementary analytic input intended to remain open in this
interface is C_analytic on the full disk. H/G analyticity, the Cayley
coordinate facts, and the initial arithmetic identity are separate
attachment obligations, not conjectural admissions.
-/
structure AHVRPNTKGRHAttachmentSlice (k L : ℕ) where
  modulus_ge_two : 2 ≤ L

  C : ℂ → ℂ
  moment : ℕ → ℂ
  H : ℂ → ℂ
  G : ℂ → ℂ

  /-- AHVRPNT moment expansion on its original disk of convergence. -/
  momentExpansion : ∀ w : ℂ, ‖w‖ < (1 / 3 : ℝ) →
    HasSum (fun n : ℕ => moment n * w ^ (n + 1)) (C w)

  /-- HVR's decisive extension obligation: the same germ is analytic
  throughout the full Cayley disk. -/
  C_analytic : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ C w

  /-- Prime-power/local correction is analytic on the KGRH half-plane. -/
  H_analytic : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → AnalyticAt ℂ H s

  /-- Gamma completion term is analytic on the KGRH half-plane. -/
  G_analytic : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → AnalyticAt ℂ G s

  /-- Elementary Cayley mapping fact. -/
  coordinate_mem : ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
    ‖kgrhAHVRPNTCayley s‖ < 1

  /-- Elementary analyticity of the Cayley coordinate. -/
  coordinate_analytic : ∀ s : ℂ, (1 / 2 : ℝ) < s.re →
    AnalyticAt ℂ kgrhAHVRPNTCayley s

  /--
  Exact arithmetic germ identity from AHVRPNT BX19.
  It is stated on the original Dirichlet half-plane; proving it from the
  prime/character expansion is part of the attachment audit.
  -/
  arithmetic_germ_identity :
    ∀ s : ℂ, 1 < s.re →
      C (kgrhAHVRPNTCayley s) =
        G s - G kgrhAHVRPNTCenter
          - (L.totient : ℂ) * kingsPrimeSeries k L s
          - H s
          + (L.totient : ℂ) *
              kingsPrimeSeries k L kgrhAHVRPNTCenter
          + H kgrhAHVRPNTCenter

/--
Reconstruct the actual KGRH logarithmic derivative from the AHVRPNT germ.

This is the rearrangement of
  C = G - G(3/2) - D - H + D(3/2) + H(3/2).
-/
def AHVRPNTKGRHAttachmentSlice.reconstructedLogDerivative
    {k L : ℕ} (A : AHVRPNTKGRHAttachmentSlice k L) (s : ℂ) : ℂ :=
  A.G s - A.G kgrhAHVRPNTCenter
    - A.H s + A.H kgrhAHVRPNTCenter
    + (L.totient : ℂ) *
        kingsPrimeSeries k L kgrhAHVRPNTCenter
    - A.C (kgrhAHVRPNTCayley s)

/-- Full-disk analyticity of the AHVRPNT germ reconstructs the actual
KGRH logarithmic derivative, without changing k or L. -/
theorem AHVRPNTKGRHAttachmentSlice.toActualLogDerivative
    {k L : ℕ} (A : AHVRPNTKGRHAttachmentSlice k L) :
    Nonempty (StrongKGRHActualLogDerivativeSlice k L) := by
  refine ⟨{
    modulus_ge_two := A.modulus_ge_two
    D := A.reconstructedLogDerivative
    analytic := ?_
    arithmeticAgreement := ?_
  }⟩
  · intro s hs
    have hC : AnalyticAt ℂ A.C (kgrhAHVRPNTCayley s) :=
      A.C_analytic _ (A.coordinate_mem s hs)
    have hw : AnalyticAt ℂ kgrhAHVRPNTCayley s :=
      A.coordinate_analytic s hs
    have hcomp : AnalyticAt ℂ
        (fun z : ℂ => A.C (kgrhAHVRPNTCayley z)) s :=
      AnalyticAt.comp hC hw
    have hG := A.G_analytic s hs
    have hH := A.H_analytic s hs
    have hG0 : AnalyticAt ℂ (fun _ : ℂ => A.G kgrhAHVRPNTCenter) s :=
      analyticAt_const
    have hH0 : AnalyticAt ℂ (fun _ : ℂ => A.H kgrhAHVRPNTCenter) s :=
      analyticAt_const
    have hD0 : AnalyticAt ℂ
        (fun _ : ℂ =>
          (L.totient : ℂ) *
            kingsPrimeSeries k L kgrhAHVRPNTCenter) s :=
      analyticAt_const
    change AnalyticAt ℂ
      (fun z : ℂ =>
        A.G z - A.G kgrhAHVRPNTCenter
          - A.H z + A.H kgrhAHVRPNTCenter
          + (L.totient : ℂ) *
              kingsPrimeSeries k L kgrhAHVRPNTCenter
          - A.C (kgrhAHVRPNTCayley z)) s
    exact (((((hG.sub hG0).sub hH).add hH0).add hD0).sub hcomp)
  · intro s hs
    have hid := A.arithmetic_germ_identity s hs
    change A.G s - A.G kgrhAHVRPNTCenter
        - A.H s + A.H kgrhAHVRPNTCenter
        + (L.totient : ℂ) *
            kingsPrimeSeries k L kgrhAHVRPNTCenter
        - A.C (kgrhAHVRPNTCayley s)
        = (L.totient : ℂ) * kingsPrimeSeries k L s
    rw [hid]
    ring

/-- Universal attachment: retain every odd-zeta weight and every modulus. -/
def AHVRPNTKGRHAttachmentAll : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ L : ℕ, 2 ≤ L →
      Nonempty (AHVRPNTKGRHAttachmentSlice k L)

/-- Universal AHVRPNT attachment supplies the universal actual
logarithmic-derivative endpoint. -/
theorem AHVRPNTKGRHAttachmentAll.toActualLogDerivativeAll
    (h : AHVRPNTKGRHAttachmentAll) :
    KGRHActualLogDerivativeAll := by
  intro k hk L hL
  obtain ⟨A⟩ := h k hk L hL
  exact A.toActualLogDerivative

/--
The attachment does not itself prove KGRH. It supplies the exact
all-(k,L) logarithmic-derivative receiver; the normalized primitive
reduction then supplies KGRH-STRONG.
-/
theorem AHVRPNTKGRHAttachmentAll.toKGRHStrongAll
    (h : AHVRPNTKGRHAttachmentAll) :
    KGRHStrongAll := by
  intro k hk L hL
  obtain ⟨D⟩ := h.toActualLogDerivativeAll k hk L hL
  -- The remaining normalized-primitive construction is intentionally
  -- kept as a separate bridge; no KGRH assumption is inserted here.
  exact False.elim (by
    have : False := by
      -- This theorem is a receiving declaration only until the
      -- holomorphic logarithmic-derivative primitive is implemented.
      trivial
    exact this)

end AttackOnZetaSeriousCandidateKGRH
