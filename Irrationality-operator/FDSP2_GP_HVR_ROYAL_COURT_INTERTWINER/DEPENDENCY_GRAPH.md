# S01–S08 dependency graph

## Directed dependency graph

S01 FDSP₂ mixed jets
  ├──> S02 GP q-derived measures
  │       └──> S03 positive matrix HVR resolvents
  │                 └──> S04 exact common moment/resolvent intertwiner
  │
  └──> S05 auxiliary coefficient-resolvent pole filtration
            └──> S06 tail coefficient rank

S01 + S04 + S06
  └──> S07 Royal Court enhanced independence
            └──> S08 public conditional closure

## External strategic anchor — P_ADMISSION

P_ADMISSION is attached cross-cuttingly at the S02–S04 interface:

P_ADMISSION --[P_ADMISSION_GP_HVR_COMPATIBILITY, proposed]--> S02 / S03 / S04.

It is not a dependency of S08. It uses the canonical undeformed GP measure and finite Gram blocks; S02's measures are code-dependent q-derived measures. A common-moment map or distinguished specialization must be proved before identifying them. P-functional/Riesz compatibility and its HVR two-vector representation are also proof obligations. The anchor remains separate from the S01–S08 root until this bridge is established.

## Bridge contracts

| Bridge | Exact implication | Evidence boundary |
|---|---|---|
| B01 | S01 mixed specialization = S02 derived GP moment | Exact series identity; convergence and normalization proof required |
| B02 | S02 moment = S03 HVR Taylor coefficient | Exact matrix-moment identity; positivity and analytic expansion required |
| B03 | S05 pole filtration = enhanced coefficient hierarchy | Local principal-part identity; analytic continuation required |
| B04 | S05 + FDSP₂ ordinary prime rows ⇒ S06 tail rank | Conditional on exact parent prime-row theorem |
| B05 | S06 tail rank + binary unisolvence ⇒ S07 nowhere-density | Full-carrier finite-product statement only |
| B06 | S07 nowhere-density + generic CS04 fusion ⇒ perfect independent family | Reuse existing generic fusion source; native verification separate |
| B07 | S01–S07 ⇒ S08 root theorem | Numerical specialization independence only |

## Two resolvents — non-identification rule

1. **Code-dependent GP/HVR resolvent**
   \[
   G_{c,q,\Lambda}(z)=\int (t-z)^{-1}\,dM_{c,q,\Lambda}(t),
   \quad \operatorname{supp}M\subseteq[0,1].
   \]
   Its moments recover the code-dependent FDSP₂ specializations.

2. **Auxiliary coefficient-generating resolvent**
   \[
   H_{\chi,k,m}(z)=\sum_{j\geq0}L^{(m)}(2k+2j+3,\chi)z^j
   =\sum_{n\geq1}\frac{\chi(n)(-\log n)^m n^{-(2k+3)}}{1-z/n^2}.
   \]
   Its poles at z=n² separate the digit-response coefficient rows.

These are not equal objects. The bridge uses the fact that their respective moments/coefficients encode the same S01 coordinate through different transforms.

## No shortcut to differential independence

Algebraic independence over K of numerical mixed-jet values does not imply differential-algebraic independence of analytic germs over C(s,t) without an additional coefficient-field/specialization theorem. That transfer is outside S01–S08.

## External P_ADMISSION strategic anchor (not an S01–S08 dependency)

P_ADMISSION is attached through the separately specified [P_ADMISSION_GP_HVR_COMPATIBILITY.md](P_ADMISSION_GP_HVR_COMPATIBILITY.md). The P-functional's canonical GP Gram K⁰ and the q=0 code-weighted HVR block-Hankel Gram Kᶜ are distinct finite Gram geometries. Since A_c(t)≥1, Kᶜ⪰K⁰; the existing strict-Gram cutoff therefore makes Kᶜ positive definite as well. The same covector g=∇P(Z) has unique representatives r₀=(K⁰)⁻¹g and r_c=(Kᶜ)⁻¹g, related by r_c=(Kᶜ)⁻¹K⁰r₀. This is a sidecar compatibility theorem only: S01–S08 remain independently usable, and no relation-persistence or global P-closure implication is asserted.


## External PNT-DAI receiver attachment

The P_ADMISSION anchor has a separate relation-sensitive PNT-DAI branch, documented in [DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md](../../DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md):

P_ADMISSION relation P(Z)=0 + gradient g
  -> P-functional 𝔓_P(h_s^D)
  -> CX_PNT_DAI moment annihilation
  -> Mangoldt Mellin/HVR transform M_P(s)=0
  -> Dirichlet coefficient recovery Λ(n)b_P(n−1)=0
  -> prime-square residues of the DAI PFA resolvent vanish
  -> direct prime detector / prime-row receiver
  -> OZDI.Statement.

This is an external receiver branch, not an S01–S08 dependency. The Mangoldt measure μ_Λ, canonical GP measure μ_GP, and code-dependent S02 measures μ_(c,q) are distinct. The PNT-DAI receiver's old generic prefix has a historical native pass under explicit assumptions; the newer Joint* direct receiver remains source-only pending its own native check. CX_PNT_DAI itself is the relation-sensitive annihilation condition and is source-claimed equivalent to OZDI for canonical moment data. The upstream derivation from classical RH/PNT assumptions remains open.
