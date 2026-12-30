# Positive density for the ordinary basin of 1

This note gives a paper argument for strict positivity, starting with the joint discrepancy bound used in the r7 dependency chain. It is independent of the estimates for the fixed numerical constant. The Lean target in the parent directory uses a related one-sided estimate from GoodPaths. This note gives an independent proof with forty-bit blocks.

## 1. Fixed length inverse operators

Write \(H\) for the shortcut map and let \(o_t(n)\) count its odd inputs in the first \(t\) steps. For \(y\ge1\) put

\[
 (R^t f)(y)=\sum_{H^t n=y}\frac{3^{o_t(n)}}{2^t}f(n),
 \qquad W_t=R^t1.
\]

The sum is over positive integers and \(n\le 2^t y\). Splitting paths shows this is indeed a power, with
\(Rf(y)=f(2y)/2+(3/2)\mathbf1_{y\equiv2\pmod3}f((2y-1)/3)\),
where the second term is used only when legal. The homogeneous mass in r7 is \(W_t(4)\).

A function on \(q\) ternary digits is a function of its argument modulo \(3^q\) on positive integers. Write \(\langle f\rangle\) for its finite average over \(1,\ldots,3^q\), unchanged by using more digits, and \(\|f\|_1=\langle |f|\rangle\). A prescribed sequence of \(t\) inverse operations with \(h\) odd operations contributes a function of at most \(q+h\) digits if applied to \(f\), and its mean is \(2^{-t}\langle f\rangle\). Indeed, doubling permutes the classes, and the legal third for an odd operation maps bijectively to the classes one digit shorter. This proves the claim one bit at a time, including the factor 3 for a legal odd operation. In particular \(\langle W_t\rangle=1\). Any restriction on the sequence of inverse bits alone multiplies this last mean by its probability under fair independent bits.

## 2. An integrable difference from the joint discrepancy

Use the definitions `freq`, `diff`, `err`, and `Joint` in `CollatzUniformPrefixBound.Spine.Words`. At fixed odd count \(h\), set \(f_h(v)=\mathrm{freq}(t,h,v)\), counting forward words with integer offset \(v\bmod 3^{h+1}\) in

\[
 2^t H^t n=3^h n+\operatorname{offset}(w).
\]

A word is legal from \(y\) in reverse exactly when \(2^t y-\operatorname{offset}(w)\) is divisible by \(3^h\). To see sufficiency, peel off the last forward step. The offset satisfies
\(\operatorname{offset}(w)=2^{t-1}b+3^b\operatorname{offset}(w_{\rm prev})\),
where \(b\in\{0,1\}\) is the last bit. For \(b=1\) divisibility first implies \(3\mid2y-1\). In either case substitution reduces to the previous word. Legal steps give positive integers and the recorded parity, so distinct words give distinct starts.

Now \(W_{t+1}-W_t=R^t(R1-1)\) with \(R1(n)-1=(3\mathbf1_{n\equiv2\pmod3}-1)/2\). The three lifts of an offset modulo \(3^h\) specify the three possible residues of \(n\) modulo 3. Consequently, with \(v_h=2^t y-2\cdot3^h\bmod3^{h+1}\),

\[
 W_{t+1}(y)-W_t(y)=2^{-t-1}\sum_{h=0}^t3^h
   \big(2 f_h(v_h)-f_h(v_h+3^h)-f_h(v_h+2\cdot3^h)\big).
\]

Since \(2^t\) is invertible modulo \(3^{h+1}\), averaging the absolute values gives

\[
 \|W_{t+1}-W_t\|_1\le \frac{\mathrm{err}(t)}{6\cdot 2^t}. \tag{1}
\]

The r7 imports give `joint_of_primitive 3 (primitive_decay 6)`. Thus \(\mathrm{err}(t)/2^t\le L_0/t^3\) for \(t\ge1\) for some finite \(L_0\). Only this cubic case is needed.

## 3. Good inverse blocks

Retain inverse words of length \(40i\) if their odd counts \(h_{40j}\), starting at the target, satisfy \(h_{40j}\le22j+40\) for all \(j\le i\). Write \(K_i\) for this restricted operator and \(G_i=K_iW_i\). Clearly \(0\le G_i\le W_{41i}\), and \(G_i\) uses at most \(41i\) ternary digits.

Set \(\rho=(11/10)^{40}(5/6)^{22}<5/6\). Applying Markov's inequality to \((6/5)^{h_{40j}}\) gives probability of failure at \(j\) at most \((5/6)^{40}\rho^j\). The sum over positive \(j\) is at most \(5(5/6)^{40}<1/2\). Section 1 therefore gives

\[
 \langle G_i\rangle\ge 1/2. \tag{2}
\]

For each \(f\) on \(q\le3i\) digits we have

\[
 \|K_i f\|_\infty\le C(i+1)\|f\|_1. \tag{3}
\]

Here is the counting proof. Write \(s_a\) for the bit positions of the odd inverse operations, beginning at 1. The endpoint of a legal path with \(h\) such operations is
\(n=2^{40i}(y-\beta)/3^h\) with \(\beta=\sum_{a=1}^h3^{a-1}2^{-s_a}\).
In block \(j+1\) the prior count is at most \(22j+40\), and the added sum is at most
\(3^{80}(3^{22}/2^{40})^j\).
Since \(3^{22}/2^{40}<1/2\), we have \(0\le\beta\le2\cdot3^{80}\).
At fixed \(h,y\), the possible \(n\)'s are distinct by forward determinism and lie in an interval of length at most \(2\cdot3^{80}2^{40i}/3^h\). Each residue modulo \(3^q\) thus occurs at most that length divided by \(3^q\), plus one. Multiplying by the path weight bounds this part of the sum of absolute values by
\((2\cdot3^{80}+3^{h+q}/2^{40i})\|f\|_1\).
We have \(h+q\le25i+40\) and \(3^{25}<2^{40}\). Summing over at most \(40i+1\) values of \(h\) proves (3).

## 4. A common positive residue class

Put \(E_i=K_iW_{i+41}\). By telescoping (1) and using (3), for \(i\ge45\) we get

\[
 G_i-E_i\le K_i|W_i-W_{i+41}|
 \le \frac{C(i+1)}6\sum_{r=0}^{40}\frac{\mathrm{err}(i+r)}{2^{i+r}}. \tag{4}
\]

The functions to which we apply (3) use at most \(i+41\le3i\) digits.
The difference \(E_i-G_{i+1}\) comes from paths passing the first \(i\) checks and failing the next one. Take \(h=\lfloor i/40\rfloor\). Passing at \(i-h\) forces the next \(40(h+1)\) bits of a failing path to have more than \(22(h+1)\) ones. Remove the intervening constraints and keep only this excess. The resulting unrestricted suffix operator on \(W_{i+1}\) has nonnegative output \(F\), mean at most \(\rho^{h+1}\) by the same moment calculation, and uses at most \(40(h+1)+i+1\le3(i-h)\) digits for \(i\ge45\). Hence

\[
 0\le E_i-G_{i+1}\le K_{i-h}F\le C(i+1)\rho^{h+1}. \tag{5}
\]

The bounds in (4) and (5) are uniform in the positive target and their sum over \(i\) converges. Indeed, the first is \(O(i^{-2})\) and the second decays geometrically up to a linear factor. Choose one \(I\) so large that their entire tail is at most \(1/4\). By (2) there is a positive representative \(y\) with \(G_I(y)\ge1/2\). For **every** \(z>0\) congruent to \(y\bmod 3^{41I}\), the same lower bound holds at \(I\). Summing the one-sided differences gives

\[
 W_{41j}(z)\ge G_j(z)\ge 1/4\qquad (j\ge I). \tag{6}
\]

## 5. Transfer to the ordinary basin

The imported theorem `CollatzAP.odd_meets_ternary_residue` gives a positive odd \(z\) meeting the trajectory of 1 in any prescribed residue class. To exclude 1 and 2, put \(m=3^{41I}\), prescribe \((y\bmod m)+3m\) modulo \(9m\), and use that the least representative is at least 3. Thus \(z\) is in the inverse layer at 4 at some depth \(s\), by `Inverse.mem_success_iff`.

Using just this term of the nonnegative cut and (6) gives
\[
 4A_{s+41j}(4)\ge W_{s+41j}(4)\ge
 \frac{3^{o_s(z)}}{4\cdot 2^s}\qquad(j\ge I).
\]
Here \(A_t(4)=\sum_{H^t n=4}1/n\). The first inequality is `Inverse.weight_le`. The r7 limit gives \(A_t(4)\to A\) and the ordinary basin density is \(A/\mu\) with \(\mu=\log(4/3)/2>0\). Therefore

\[
 \boxed{\delta_1\ge \frac{3^{o_s(z)}}{16\cdot2^s\mu}>0.}
\]

This argument gives no prescribed size for \(I\) or \(s\). It does not show that the density is one. The finite estimate (1) is the binary version of the smoothing argument of CollatzParitySwitch revision 5, Appendix B. This version works directly with the homogeneous weights used by r7.

## 6. The separate numerical constant

The project's Natural Clock derivation gives a shorter paper route to the numerical endpoint if its estimates NC91 and NC120 are used. These are paper inputs awaiting Lean verification. In the notation of that derivation let \(U_k(4)\) be the sum of the homogeneous weights at depth \(2k\) restricted by \(20h_{2j}\le21j\) for every \(j\le k\). This is exactly \(S_0\) since \(X_j=h_{2j}-j\). The class of legal words is in bijection with the contributing positive starts, as in section 2. Thus \(U_k(4)\le W_{2k}(4)\).

The constant mark \(1\) in NC91 yields \(U_k(4)\to\Gamma_0(4)\). Since \(4\) is a unit modulo 3, NC120 gives \(\Gamma_0(4)\ge\alpha\ge\kappa_8\). The normalization is exactly
\[
 Q=2^{40},\quad L=3^{2^{34}},\quad
 \kappa_8=\frac{99}{1000}\frac{(2L)^Q}{4^{QL}}.
\]
It follows from \(4A_{2k}(4)\ge U_k(4)\) that
\(\delta_1\ge\kappa_8/(4\mu)=99(2L)^Q/(2000\log(4/3)4^{QL})\).
This application of the two paper estimates needs neither a separate finite rank comparison at the cut nor a new assumption about the ordinary Collatz conjecture. Sections 1–7 of the companion note prove the row inequality independently. Section 8 combines the resulting stronger inequality with NC91 and NC113 on just one residue class.

## 7. Lean status

The native r7 result is bound to source `01019669b92532c024f1661a1e9b2dd5711448df`. It establishes the density limit and a conditional quantitative result. The new Lean entry point imports GoodPaths.Tail to obtain a common class. The proof in sections 1–5 above uses the cubic joint bound directly, with different block parameters. For the new Lean statement, the lower estimate of 1/14 on that class gives a bound for the sum of all the captured weights in every finite inverse layer. Some such layer has strictly positive captured weight by the residue theorem. The Lean numerical bridges expose their additional estimates in their signatures. Only a separate, matching native result can establish that a new target compiled.
