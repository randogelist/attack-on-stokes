# Higher precision from a chain of odd predecessors

**Paper derivation with finite checks.** The Lean proof uses the shorter two-level construction in [Chain.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Chain.lean). This note gives a proposed replacement for its coverage lemma. A [specialized quartic construction](Quartic.md) uses fewer odd steps for the case of three layers. No part of the improved numerical claim below has been added as a Lean hypothesis.

## Claim

Fix positive integers $k,s,b,d$ with $bd\ge s+1$. Put $T=3^s$, $q=3^b+1$, $R=2^T$ and
$$U_\ell=3^{\ell(s+1)-1}.$$
Given any unit $y$ modulo $U_{k+1}$, the construction produces a positive $x\equiv y\pmod{U_{k+1}}$ reaching 4 in fewer than
$$2\cdot 3^{s+D+b+p}$$
shortcut steps. Here $D$ counts odd steps in the chain, independently of the cutoff parameter in the density estimate. For fixed $k$, the path exponent is $s+O_k(\sqrt{s})$ when $b,d$ have order $\sqrt{s}$.

At each level $\ell=1,\ldots,k$ make a list of targets. Use $\ell-1$ copies of 1, then $\ell-r+1$ copies of each $r=2,\ldots,\ell$. Index this list from zero. For target $r_j$, take the least positive multiple $t_j$ of $r_j$ exceeding the sum of all earlier strides. Define
$$c_j=t_j-t_j/r_j,\qquad W_\ell=1+\sum_j t_j.$$
Let $M$ be the length of the list at level $k$ and take
$$D=1+d\sum_{\ell=1}^k W_\ell,\qquad p=\min\{a\in\mathbb N:3^a\ge 10kd5^M\}.$$

## Reverse iteration

Write $0=L_0<L_1<\cdots<L_D$. If
$$x=\frac{4\cdot 2^{L_D}-\sum_{i=0}^{D-1}3^{D-1-i}2^{L_i}}{3^D}$$
is integral, then all the reverse steps
$$3x_{i-1}+1=2^{L_i-L_{i-1}}x_i,\qquad x_D=4,\qquad x_0=x$$
are integral. Reduce the numerator modulo 3, cancel $2^{L_{D-1}}$, and repeat after dividing by 3. Every new predecessor is positive and odd. The shortcut takes it forward to $x_i$ in $L_i-L_{i-1}$ steps.

After fixing the internal baseline exponents, choose $L_D$ above every possible perturbed $L_{D-1}$ so that $x$ is integral and $x\equiv y\bmod T$. This asks for
$$4\cdot2^{L_D}\equiv3^D y+\sum_{i=0}^{D-1}3^{D-1-i}2^{L_i}\pmod{3^D T}.$$
The last summand makes the right side a unit. The doubling lemma of [Lifts.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Lifts.lean) gives this choice. We keep $L_D$ fixed and perturb only the internal exponents.

## Arrangement within a block

For each level reserve $d$ disjoint consecutive blocks of width $W_\ell$ in slots $1,\ldots,D-1$. In a block starting at slot $i$, assign a base exponent $B$ and one digit $0\le m<q$. Put $H=1+2\cdot3^{D+b}$ and $h_j=5^j H$. Every subset $A$ of the target list's indices determines an active slot
$$I=i+\sum_{j\in A}t_j,\qquad v_A=3^{\sum_{j\notin A}c_j}.$$
Its initial exponent is $B+T\sum_{j\in A}h_j$. Increase it by $2T3^I v_A m$.

Both the slot and the baseline exponent sums are strictly ordered by the largest differing index. Consecutive active exponents have at least $TH$ space between them, while $3^I v_A\le 3^{D-1}$. Even after the maximum earlier shift there is more than $D$ space left, enough to insert fixed exponents at all inactive slots. Both ends of every block are active.

## The cancellation identity

Let $\nu$ denote the exponent of 3 in a rational number, setting $\nu(0)=+\infty$. Cubing gives $\nu(4^T-1)=s+1$ and $\nu(R+1)=s+1$. Write $z=4^T-1$. The amount subtracted from the original $x$ by an active slot, divided by its baseline power of two, is the integer
$$\frac{(1+z)^{3^I v_A m}-1}{3^{I+1}}.$$

In the binomial expansion use a common finite upper limit at least $3^I v_A(q-1)$ for every slot of the block. The extra binomial coefficients vanish at the integer arguments. Expand each falling factorial in powers of its argument. For degree $a$ in the digit, the sum over active slots contributes the factor
$$M_a(R)=\prod_j\left(3^{a c_j}+3^{(a-1)t_j} R^{h_j}\right).$$
Indeed, the slot-dependent part after extracting $2^B$ and $3^{(a-1)i}$ is $v_A^a3^{(a-1)(I-i)}R^{\sum_{j\in A}h_j}$. Summing over subsets gives the product.

Before $M_a(R)$, the term from binomial degree $n\ge a\ge1$ has valuation at least
$$n(s+1)-1+(a-1)i-\nu(n!)\ge a(s+1)-1.$$
Here $\nu(n!)\le(n-1)/2$ and $i\ge1$. For $a=1$ the first term is $z/3$, of valuation $s$, and every later term has strictly larger valuation.

For a factor targeting $r_j=a$, both powers of three have the same exponent. The factor therefore contains $1+R^{h_j}$ of valuation exactly $s+1$, because $h_j$ is odd and coprime to 3. At $a=1$ every other factor is a unit. Consequently
$$\nu(M_1)=(\ell-1)(s+1),\qquad \nu(M_a)\ge(\ell-a+1)(s+1)\quad(2\le a\le\ell).$$
All nonlinear terms vanish modulo $U_{\ell+1}$, including all $a>\ell$. The linear coefficient after extracting $2^B$ is $U_\ell$ times a unit. It is the same at each block of this level, since the base slot $i$ drops out at degree one. Choose a common finite upper limit for the full level to see this directly.

## Choosing the digits and bounding the cost

Choose the base of block $j=0,\ldots,d-1$ at each level so that $2^B\equiv q^j\bmod 3T$. Starting one above the preceding maximum, this costs at most $4T$ by the doubling lemma. At level $\ell$ the amount subtracted is congruent to
$$U_\ell c\sum_{j=0}^{d-1}q^j m_j\pmod{U_{\ell+1}}$$
for a common unit $c$ modulo $3T$. Since $q^d\ge3T$ and $U_{\ell+1}/U_\ell=3T$, the digits can cancel the current error $(x-y)/U_\ell$ after division by $c$ modulo $3T$. The disjoint blocks change $x$ additively. Starting at $U_1=T$ this reaches $U_{k+1}$.

Each block costs at most $4T+TH5^M+2T3^{D-1+b}$ including maximum shifts. The final adjustment costs at most $4T3^{D-1}$. Thus $L_D<2T3^{D+b+p}$ by the choice of $p$.

## Numerical check

For desired precision $3^N$, use $s=\lceil(N+1)/(k+1)\rceil-1$. The [short barrier calculation](../../CollatzDeltaOne/PrimeTransfer/Prices/NarrowDensity.lean) uses $N=250308000000000000003$. The choice $k=10$, $d=36$, $b=632090909090909091$ gives $s=22755272727272727273$, $D=649157874290516125$ and $p=87$, hence rank $s+D+b+p+1=24036521510654152577$. Applying the decimal conversion in [Unconditional.lean](../../CollatzDeltaOne/PrimeTransfer/Prices/Unconditional.lean) to this paper construction would give
$$\delta_1>10^{-10^{11468335896242808516}}.$$

Run `python -B moment_lift.py` to reproduce the ranks and test the block changes directly at $s=2$, levels 1 through 4. These tests cover the digit changes at those sizes. They do not verify the general theorem in Lean.
