# C₀ → C₁: analytic upgrade from zero-free continuation

Status: B-Tier derivation complete; Lean implementation pending.  
Signal: ! — useful closure of the analytic interface.

## 1. Inputs

Fix a finite polynomial observable \(F\) and a selected modulus \(L=j!\geq2\). Let
\[
K(s)=K_{F,L}(s)
\]
be the initial KINGS product on \(V=\{s:\Re s>1\}\), and let
\[
H:U\to\mathbb C,\qquad U=\{s:\Re s>1/2\},
\]
be the C₀ continuation.

The C₀ witness supplies:
1. \(H\) is holomorphic on \(U\);
2. \(H(s)\ne0\) on \(U\);
3. \(H(s)=K(s)\) for every \(s\in V\);
4. the selected initial KINGS analytic certificate, including holomorphy of \(K\) and
\[
D_{F,L}(s)=-K'(s)/K(s)\qquad(s\in V).
\]

The fourth item is the initialAnalytic witness carried by StrongKGRHContinuation; its unconditional derivation is recorded in INITIAL_KINGS_ANALYTIC_DERIVATION.md.

## 2. Derive the continued logarithmic derivative

Since \(H=K\) on the open set \(V\), their complex derivatives agree there:
\[
H'(s)=K'(s)\qquad(s\in V).
\]
Using \(H=K\) and the initial logarithmic-derivative identity,
\[
D_{F,L}(s)
=-\frac{K'(s)}{K(s)}
=-\frac{H'(s)}{H(s)}
\qquad(s\in V).
\]

Define on all of \(U\)
\[
\widetilde D_{F,L}(s):=-\frac{H'(s)}{H(s)}.
\]
Because \(H\) is holomorphic and nowhere zero on \(U\), both \(H'\) and \(1/H\) are holomorphic there. Hence \(\widetilde D_{F,L}\) is holomorphic on \(U\), in particular analytic at \(s=1\).

It agrees with the initial Dirichlet series on \(V\):
\[
\widetilde D_{F,L}(s)=D_{F,L}(s)\qquad(s\in V).
\]

This constructs every field required by StrongKGRHCertificate from the C₀ witness and its initial analytic certificate. Thus C₀ → C₁ is a theorem, not an additional conjectural input.

## 3. C₁ → B

Analyticity at \(s=1\) gives continuity there. Therefore
\[
\lim_{\sigma\downarrow1}
(\sigma-1)\widetilde D_{F,L}(\sigma)=0.
\]
On real \(\sigma>1\), \(\widetilde D_{F,L}(\sigma)=D_{F,L}(\sigma)\), so
\[
\boxed{\lim_{\sigma\downarrow1}
(\sigma-1)D_{F,L}(\sigma)=0.}
\]
Applying this to every selected cofinal C₀ modulus gives weak KINGS admission B.

## 4. Formalization obligations

The Lean bridge should use only:
- equality of analytic functions on an open set implies equality of their derivatives there;
- analyticity of the derivative of an analytic function;
- analyticity of the reciprocal of an analytic function that is nonzero;
- closure of analytic functions under multiplication;
- restriction of the continued logarithmic derivative to the real axis.

No prime number theorem or new arithmetic conjecture is used in C₀ → C₁.

## 5. Evidence boundary

The implication is complete on paper. The Lean source now contains `analyticAt_neg_deriv_div` and `strongKGRHAnalyticUpgrade_of_initialIdentity`. The latter transfers the initial derivative identity using `Filter.EventuallyEq.deriv_eq` on the open half-plane where the continuation agrees with the initial product. StrongToWeak then derives the Abelian limit directly. Compilation and kernel checking remain pending.

No Lean compilation or kernel verification is claimed.
