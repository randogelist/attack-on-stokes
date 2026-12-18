# FDSP₂ ordinary germs + P-admission ⇒ OZDI

**Canonical B-Tier record:** [FDSP2_ORDINARY_P_ADMISSION_TO_OZDI_B-TIER.txt](FDSP2_ORDINARY_P_ADMISSION_TO_OZDI_B-TIER.txt)

## Conditional theorem

Let
\[
Z_{k,m}=\zeta^{(m)}(2k+3),\qquad k,m\geq0.
\]

Let \(P\) be a finite-support polynomial over \(\mathbb Q\), and write
\[
a_{k,m}(P)=
\left.\frac{\partial P}{\partial X_{k,m}}\right|_{X=Z}.
\]
Define
\[
b_P(N)=\sum_{k,m}a_{k,m}(P)
\frac{(-\log(N+1))^m}{(N+1)^{2k+3}},
\qquad
H_P(z)=\sum_{N\geq0}\frac{b_P(N)}{1-z/(N+1)^2}.
\]

The explicit input is
\[
\mathrm{CX}_{P\text{-admission}}:
P(Z)=0\Longrightarrow H_P\equiv0.
\]

FDSP₂ supplies algebraic independence of the ordinary right-half-plane germs. Its trivial-character subfamily contains
\[
s\longmapsto\zeta^{(m)}(s+2k+3).
\]

For
\[
G_P(s)=\sum_{k,m}a_{k,m}(P)\zeta^{(m)}(s+2k+3),
\]
absolute convergence in a sufficiently far right half-plane gives
\[
G_P(s)=\sum_{N\geq0}b_P(N)(N+1)^{-s}.
\]

P-admission and the existing P-functional boundary-recovery theorem force every \(b_P(N)\) to vanish. Hence \(G_P\) is the zero germ. FDSP₂ ordinary-germ linear independence then forces every \(a_{k,m}(P)=0\). A minimal-degree nonzero polynomial relation cannot have all evaluated partial derivatives zero in characteristic zero.

Therefore
\[
\boxed{
\mathrm{FDSP2}_{\mathrm{ordinary}}
+\mathrm{CX}_{P\text{-admission}}
\Longrightarrow\mathrm{OZDI}.
}
\]

## Scope correction

The FDSP₂ route is a valid alternative derivation of the gradient-vanishing step, but it is not needed for the shortest P-admission ⇒ OZDI proof: the existing OZDI receiver already uses the natural-index separation theorem and square-pole boundary recovery. No prime restriction is needed.

This conditional bridge does not prove P-admission. It does not derive unconditional OZDI from FDSP₂ alone. Royal Court identities and the infinite triangular transformation are outside this target.

For exact declarations, source pins, dependencies, formal obligations, and evidence classification, use the linked B-Tier record.