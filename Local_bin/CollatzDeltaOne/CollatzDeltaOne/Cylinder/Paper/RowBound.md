# An elementary steering argument for the fixed row bound

This is a paper proof candidate for `CollatzDeltaOne.RowBound` with the parameters of revision 7. It uses no estimate for continuation weights. The separate `RankComparison` premise, and Lean verification of this argument, are outside this result.

## 1. The target

Write \(H(n)=n/2\) on even inputs and \(H(n)=(3n+1)/2\) on odd inputs. Let \(o_t(n)\) count odd inputs among the first \(t\) steps. Set

\[
Q=2^{40},\qquad R=2^{34},\qquad L=3^R,\qquad s=QL,
\qquad D=3^Q,\qquad w=\frac{(2L)^Q}{4^s}.
\]

For each residue \(i\) modulo \(D\) define

\[
r_i=\sum_{\substack{1\le n\le4\cdot2^{2s}\\
                     H^{2s}(n)=4,\ n\equiv i\pmod D}}
                  \frac{3^{o_{2s}(n)}}{2^{2s}}.
\]

We will show \(r_i\ge 2w\). This implies \((3D-1)w\le 2D^2r_i\) because \(2D^2-3D+1=(2D-1)(D-1)\ge0\).

The strategy is to branch for \(s\) inverse steps and then steer each resulting unit to any prescribed residue in exactly \(s\) more steps. A unit here means an integer prime to 3. No restriction is imposed on the final residue.

## 2. A weighted moment collision

Take \(p=4096\) and \(N=3^{210}\). There are two different strictly decreasing lists \((a_j)_{0\le j<p}, (b_j)_{0\le j<p}\) in \(\{1,\ldots,N\}\) satisfying

\[
\sum_{j=0}^{p-1}3^j a_j^h=\sum_{j=0}^{p-1}3^j b_j^h\qquad(0\le h<70).
\]

Indeed the number of decreasing lists is \(\binom Np\ge (N/p)^p>3^{201p}\), by the factorwise inequality \((N-j)/(p-j)\ge N/p\). Each moment of order \(h\) is a nonnegative integer strictly less than \(3^p N^h\). The number of vectors of 70 moments is at most \(3^{70p+210\cdot2415}\), and \(70p+210\cdot2415<201p\). Apply the pigeonhole principle.

Define the integer polynomial

\[
F(X)=\sum_{j=0}^{p-1}3^j(X^{a_j}-X^{b_j}).
\]

This polynomial is nonzero. Equality of the two positive polynomials would identify the positions of every exponent by uniqueness of base-3 digits. The coefficient of \(U^h\) in \(F(1+U)\) vanishes for \(h<70\), since \(\binom{x}{h}\) is a polynomial of degree \(h\) over the rationals. Let \(d\) be the first index with nonzero coefficient \(C\). Then

\[
70\le d\le 2p-1=8191,\qquad c=v_3(C)<1{,}725{,}000.
\]

For the upper bound on \(d\), write \(F(X)=\sum_{a\in E}u_a X^a\) with distinct exponents and nonzero coefficients. If the first \(|E|\) Taylor coefficients vanished, then \(\sum_a u_a P(a)=0\) for all polynomials of degree below \(|E|\), using the binomial polynomial basis. Lagrange interpolation at these exponents gives \(u_a=0\) for each \(a\), a contradiction. Also \(|C|<3^p N^d\), and \(p+210\cdot8191<1{,}725{,}000\).

For all integers \(r>c\),

\[
v_3\big(F(4^{3^{r-1}})\big)=c+dr. \tag{1}
\]

The identity \(v_3(4^{3^j}-1)=j+1\) follows by induction from the cube expansion. In the Taylor expansion at 1 the leading term has valuation \(c+dr\) and all remaining terms have valuation at least \((d+1)r>c+dr\). This proves (1).

The same cube identity shows that 4 has order \(3^{u-1}\) modulo \(3^u\) for \(u\ge1\), so its powers run through all residues congruent to 1 modulo 3. The order of 2 is twice as large, since it is even and its square is 4. Thus its powers run through all units. Any full period of consecutive exponents suffices.

## 3. Encoding and arranging the slots

Set

\[
m=10^8,\qquad M=10^6,\qquad B=16{,}000{,}000{,}000,\qquad P=m+Q.
\]

We claim every unit \(u\) modulo \(3^P\) has a representation

\[
u\equiv\sum_{j=0}^{m-1}3^j 2^{e_j}\pmod{3^P},
\qquad s>e_0>e_1>\cdots>e_{m-1}\ge0. \tag{2}
\]

All sums used to prove (2) are in \(G=\mathbb Z/3^P\mathbb Z\). Write \(J=3^m G\), a subgroup of cardinality \(D\). Split the \(m\) slots into 100 consecutive blocks of \(M\) slots each. For block \(i\), starting at \(a=iM\), reserve the following successive groups.

- The leading control slot \(a\).
- One slot \(a+1\) for the lowest digits of a difference in \(J\).
- 68 groups of 12,288 slots each.
- The \(M-2-68\cdot12288=164414\) unused slots.

Give each group, including each single slot and the unused group, a separate interval of \(L\) consecutive nonnegative exponents. Put all intervals in strictly decreasing order across the entire list of slots. This is possible since \(100\cdot71 L\le s\). All positions inside a group must be strictly decreasing too. Inactive slots may use any prescribed descending list in their interval, common to both words when constructing a difference.

Choose a residue \(h_i\) modulo \(3^m\) for each block so that \(\sum_i h_i=u\) modulo \(3^m\) and \(h_i\) has valuation exactly \(iM\). One can set \(h_i=3^{iM}\) for \(i>0\), and use the residual unit for \(h_0\). Let \(A_i\) be the possible sums for block \(i\) with these slots and prescribed residue \(h_i\) modulo \(3^m\).

## 4. Each block realizes all differences in the high digits

We prove \(A_i-A_i=J\). The inclusion in \(J\) follows from the prescribed residue. For the reverse inclusion let \(z\in J\) be the desired difference. We first construct the two lists except for their common leading control.

At slot \(j=a+1<m\) choose exponents \(e,e'\) in its interval with

\[
3^j(2^e-2^{e'})\equiv z\pmod{3^{m+B}}.
\]

Indeed, after fixing \(e'\), the desired value of \(2^e\) modulo \(3^{m+B-j}\) is a unit since \(3^m\mid z\). The interval covers a full period, since \(m+B<R\).

Process the 68 high groups successively. On entering group \(k\), where \(1\le k\le68\), the residual difference is divisible by \(3^{m+kB}\) modulo \(3^P\). Write \(U=\min(P,m+(k+1)B)\). If the residual already vanishes modulo \(3^U\), use identical assignments throughout this group. Otherwise its valuation \(v\) satisfies

\[
m+kB\le v<U,\qquad 1\le U-v\le B.
\]

Let \(t\) be the index of the group's first slot. Choose \(0\le j_0<d\) and \(r\) via Euclidean division

\[
v-t-c=dr+j_0.
\]

Here \(v-t\ge B\) since \(t<m\). The bound \(c+d(c+1)<B\) follows from §2. Hence \(r>c\), while \(r<P/70<B\). The consecutive positions \(t+j_0,\ldots,t+j_0+p-1\) fit within this group since \(j_0+p\le8190+4096<12288\).

Write the group's interval as \([E,E+L-1]\) and set \(E'=E+12288\). In those \(p\) positions, use respectively the two lists

\[
E'+2\ell+2a_j3^{r-1},\qquad E'+2\ell+2b_j3^{r-1}
\qquad(0\le j<p).
\]

We may interchange the lists and take any \(0\le\ell<3^B\). Each list is strictly decreasing. There is room for the preceding and following positions to use common larger and smaller exponents in the same interval, since the total required width is at most \(24576+2\cdot3^B+2\cdot3^{B+210}<L\). The resulting group difference is

\[
\pm 3^{t+j_0}2^{E'}4^\ell F(4^{3^{r-1}}).
\]

Its valuation is exactly \(v\) by (1). After division by \(3^v\), the sign and \(4^\ell\) can supply every unit multiplier modulo \(3^{U-v}\). Choose them to match the residual through this modulus. The new residual vanishes modulo \(3^U\). Since \(69B>Q\), the successive groups give the desired difference modulo \(3^P\).

The two partial sums now agree modulo \(3^m\). Both are divisible by \(3^{a+1}\). Subtract this common residue from \(h_i\) and divide by \(3^a\) to get a unit modulo \(3^{m-a}\). One common leading exponent at slot \(a\) realizes it, since its interval contains a full period of powers of 2. This changes neither the difference nor the ordering. We have proved \(A_i-A_i=J\).

## 5. From difference sets to a full sumset

For each \(i\) take \(v_i\in A_i\) and put \(C_i=A_i-v_i\subset J\). If \(C-C=J\) and \(T\subseteq J\) is nonempty, then

\[
|C+T|^2\ge D|T|.
\]

For each \(x\in J\) choose \(c_x,d_x\in C\) with \(c_x-d_x=x\). The map \((x,t)\mapsto(c_x+t,d_x+t)\) is injective, since its difference gives \(x\) and then either coordinate gives \(t\).

Starting with \(T=\{0\}\) and adding 50 of the sets \(C_i\) gives size at least \(D^{1-2^{-50}}>D/2\), using \(D=3^Q<2^{2^{50}}\). The other 50 sets satisfy the same bound. Their two sums together cover \(J\) because any two subsets of a finite group of size greater than half the group intersect after reflection and translation. Since \(u-\sum_i v_i\in J\), this proves (2).

## 6. Reversing the word

Fix a positive unit \(y\) and a desired residue \(i\) modulo \(D\). Use (2) for the unit \(u=2^s y-3^m i\) modulo \(3^{m+Q}\). At inverse time \(t_j=s-e_j\), take the odd inverse step \(x\mapsto (2x-1)/3\). At all other times take \(x\mapsto2x\).

For the first \(t\) steps let \(b\) be the number of prescribed odd steps already taken. The formal value is

\[
x_t=\frac{2^t y-\sum_{j<b}3^j2^{t-t_j}}{3^b}.
\]

Multiplying the numerator by \(2^{s-t}\) gives a multiple of \(3^b\) by (2), since all omitted terms contain \(3^b\). Thus every intermediate value is integral. Starting at a positive integer, a legal odd inverse step produces a positive odd integer and a doubling produces a positive even integer. Both return to the previous site under \(H\). At the final step \(x_s\equiv i\pmod{3^Q}\), and \(H^s(x_s)=y\). Also \(x_s\le2^s y\).

## 7. Branching and the row estimate

Every positive unit has at least three distinct positive unit predecessors at depth six. Take six doublings for one of them. For the other two, use one odd inverse step at the unique time \(k\in\{1,\ldots,6\}\) satisfying respectively \(2^k y\equiv4\) or \(7\pmod9\), and double at the remaining times. The intermediate quotient \((2^k y-1)/3\) is a positive unit. These paths are distinct by their parity histories, which the deterministic forward orbit recovers.

The number \(s\) is divisible by six. Iterating from 4 therefore yields at least \(3^{s/6}\) distinct units at depth \(s\). The predecessor sets from different parents at the same depth are disjoint. We have \(3^{s/6}\ge(4L)^Q\) since \(3^L\ge(4L)^6\). For instance this last inequality holds at \(L=36\) and persists by induction since \((37/36)^6<3\).

For each such unit choose one suffix from §6 attaining residue \(i\). These final sites are distinct because applying \(H^s\) recovers the intermediate unit. They lie in \([1,4\cdot2^{2s}]\), all reach 4 at depth \(2s\), and each has homogeneous weight at least \(2^{-2s}\). Hence

\[
r_i\ge 3^{s/6}2^{-2s}\ge (4L)^Q4^{-s}=2^Qw\ge 2w.
\]

This proves the stated row inequality on paper. The proof does not establish the fixed-odd-count predicate `WindowCount`, which is a sufficient condition for the row inequality and is unnecessary for this argument.

## 8. Link to the fixed numerical constant

Use the notation of the Natural Clock derivation. At rank \(Q\), the mean of \(G_Q^0\) over the \(3^Q\) classes exceeds .091 by the survival estimate and the ternary averaging identity. Choose a class \(a\) whose value is at least .091. For any positive integer \(y\) in that class apply NC113 at \(x_0=40\log 2\) and its coarse estimate at \(x_0-.22\). With \(b=\Gamma_0(y)\) and \(e=E_y(x_0-.22)\), this gives the two inequalities of `CollatzDeltaOne.Reserve.Comparison`. The r7 lemma `comparison_linear` gives
\[
 10001 b\ge 10000G_Q^0(a)-160\ge750.
\]
Thus \(b\ge750/10001>1/14\). By NC91 at the constant mark, the homogeneous weight of paths satisfying the upper pair tests at depth \(2k\) tends to \(b\). Removing these tests can only add nonnegative weights. Consequently \(W_{2k}(y)\ge1/14\) for all sufficiently large \(k\) at each such \(y\). This gives `Holds Q a`.

Use the finite cut at \(2s\). Section 7 supplies \(r_a\ge2w\). The cut contains finitely many starts, so we can take a common threshold for the continuation estimate. Hence \(4A\ge r_a/14\ge w/7>.099w\), as required. Only the single selected class needs the continuation argument. The rank estimates and convergence in this section are used as paper lemmas from the Natural Clock work. The steering argument in sections 1–7 does not use them.
