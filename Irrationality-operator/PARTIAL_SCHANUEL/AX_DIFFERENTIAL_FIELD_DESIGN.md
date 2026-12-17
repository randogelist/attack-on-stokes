# PARTIAL_SCHANUEL — differential-field design for the Ax bridge

## Purpose

This design closes the gap between the FDSP₂ right-half-plane germ theorem and the differential-field setting required by Ax. It is a prelean design, not compiled Lean source and not a discharged proof.

## 1. Common analytic tail

For fixed rho>0, the branch functions are holomorphic on

  D_rho = {s : C | 1 < Re(s) + rho log rho}.

Every f_k(s)=F(s+h_k,lambda) is holomorphic there. The domain is an open connected half-plane. The existing FDSP₂ `RightGerm` is formed using the filter `rightHalf`, which only records eventual equality as Re(s) tends to +infinity. This is enough for the branch-germ independence theorem, but a differential-field model must preserve analyticity and differentiation.

## 2. Candidate analytic germ ring

Use germs at +infinity of functions that are holomorphic on some right half-plane. Two representatives are identified when they agree on a sufficiently far-right half-plane.

Operations are induced pointwise. The resulting ring is an integral domain:
- if a product of two holomorphic tail germs is zero, one factor vanishes on a nonempty open subset of a connected common tail;
- the identity theorem forces that factor to vanish on the entire common tail;
- hence one of the two germs is zero.

Take its fraction field K. This gives a characteristic-zero field containing the FDSP₂ branch germs.

## 3. Derivation

Pointwise complex differentiation preserves holomorphy on the same tail and respects eventual equality. It therefore induces a derivation D on the analytic germ ring.

Extend D to K by the quotient rule:

  D(a/b) = (D(a)b - aD(b))/b^2.

Required Lean obligations:
1. Define the analytic-tail representative subtype and its eventual-equality setoid.
2. Prove ring operations respect the setoid.
3. Prove the quotient ring is an integral domain using the identity theorem.
4. Define differentiation on the quotient and prove the derivation laws.
5. Extend the derivation to the fraction field.

## 4. Constant field

If D(a/b)=0 in K, then on a sufficiently far-right connected tail the corresponding meromorphic quotient has derivative zero wherever its denominator is nonzero. It is locally constant there, and analytic continuation makes it a constant meromorphic germ. Thus the constants of K should be exactly the embedded copy of C.

This is a genuine proof obligation. The implementation must handle zeros of the denominator and use the identity theorem; it must not assume the constant-field identity.

## 5. Exponential elements

For each branch germ f_k, the representative exp(f_k) is holomorphic on the same tail. It satisfies

  D(exp(f_k)) = D(f_k) * exp(f_k).

Thus the Ax differential equation is represented internally in K.

## 6. Ax input and rank

The branch germs are algebraically independent over C by the FDSP₂ subfamily theorem. Hence they are Q-linearly independent modulo the constant field C.

Moreover, not all D(f_k) vanish: if they did, every f_k would be constant on the connected tail, contradicting algebraic independence of even a singleton branch family.

Apply the exact one-derivation Ax theorem from Ax, “On Schanuel's Conjectures,” Annals of Mathematics (2), 93 (1971), 252–268. The formal proof must authenticate the exact rank term and verify that the nonzero derivative gives rank one in the one-derivation setting. The intended finite consequence is

  trdeg_C C(f_k, exp(f_k) : k in I) >= |I| + 1

for each nonempty finite I.

Do not strengthen this to 2|I| without an additional derivative-rank argument. Algebraic independence of the f_k does not by itself establish the stronger derivative-rank condition.

## 7. Transfer from the analytic field to FDSP₂ germs

The field K is built from analytic tail germs, while the FDSP₂ theorem is stated in the larger filter-germ ring of all functions. There is a natural map from analytic-tail germs into the filter-germ ring. Prove it is injective using the identity theorem and the definition of eventual equality.

Then algebraic independence of the selected FDSP₂ germs implies algebraic independence of the corresponding elements in K. Conversely, an Ax-selected independent subfamily in K maps to an independent family of analytic germs, which is the input needed for numerical specialization.

## 8. Formal status

All items above are open formalization obligations. The current `AxFiniteObservationProvider` is an explicit conditional interface that bundles these steps and the Ax theorem; it is not itself a proof of them.

No global Ax axiom, `sorry`, or `admit` should be introduced. The exact Ax theorem statement must be supplied as an authenticated theorem dependency or proved in a separate module.