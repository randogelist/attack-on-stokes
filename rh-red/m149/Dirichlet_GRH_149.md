# A 149-state binary machine for Dirichlet GRH

**Construction and proof • 22 December 2026**

On a two-way infinite tape initially filled with zeros, start in state 0 at any cell. The machine has 149 working states numbered 0 through 148 and two symbols. Each action writes a bit, moves one cell left or right, and enters the next state or halts. Its only halt action is $(145,0)\mapsto(0,R,H)$. Counting a separate terminal state gives 150 states.

The claim is

$$
\boxed{M_{149}\text{ runs forever on the blank tape}
\quad\Longleftrightarrow\quad
\text{Dirichlet GRH}.}
$$

Here Dirichlet GRH includes the Riemann zeta function. It says that every zero of every primitive Dirichlet $L$-function in $0<\Re s<1$ lies on $\Re s=1/2$. Removing Euler factors leaves this open-strip assertion unchanged.

The reduction saves 49 of 198 working states. Its main change is one tape routine shared by trial division and both kinds of copying. Sections 1–3 give the unchanged arithmetic argument. Section 4 proves preservation of the first failing pair. Section 5 establishes a minimum for direct state identification on this new controller. Global optimality is open. The proof combines mathematical reasoning and executable checks, without Lean certification.

## 1. The integer test

For integers $q\ge2$ and $t\ge0$, let

$$
 U_q(t)=\prod_{\substack{1\le j\le t\\qj+1\text{ prime}}}
                    (qj+1)^{t-j}.
$$

The empty product is 1. The exact statement used by the machine is

$$
\tag{1}
 U_q(2n^2)\le U_q(n(n+q))^4
 \qquad(q\ge2,\ n\ge0,\ n+q\text{ even}).
$$

For instance $U_2(3)=3^2\cdot5=45$. The running sum of logarithms of the progression primes gives the slope of $\log U_q$. This extra summation supplies an absolutely convergent zero sum in the forward proof. The fourth power cancels the quadratic main term at a doubling. Replacing $n^2$ by $n(n+q)$ gives room for the error.

The machine walks the even diagonals $q+n=2,4,6,\ldots$, increasing $q$ from 2 to the diagonal total. It halts at a strict reversal of (1). Products can be enormous, but each comparison requires only finitely many integer operations.

## 2. Why (1) forces GRH

Fix $q$. Extend $B(t)=\log U_q(t)$ to real $t\ge0$ by

$$
 B(t)=\sum_{j\ge1,\ qj+1\text{ prime}}(t-j)_+\log(qj+1),
 \qquad D(t)=4B(t)-B(2t).
$$

Given $t\ge1$, take the smallest integer $n\ge\sqrt t$ of the same parity as $q$. Then $n<\sqrt t+2$. Monotonicity and (1) give

$$
 D(t)\ge-4[B(n(n+q))-B(t)]\ge-C_q t^{3/2}\log(2t).
$$

Indeed the interval has length $O_q(\sqrt t)$ and the right slope at $u$ is at most $u\log(qu+1)$. Choose $C_q$ large enough for the entire range. Thus $G(t)=D(t)+C_qt^{3/2}\log(2t)$ is nonnegative on $[1,\infty)$.

For $\Re s>1$ direct integration gives

$$
 \int_0^\infty D(t)t^{-s-2}\,dt
   =\frac{4-2^{s+1}}{s(s+1)} A_q(s),\qquad
 A_q(s)=\sum_{p\equiv1\ (q)}\log p\,((p-1)/q)^{-s},
$$

where $p$ ranges over primes. The integral below 1 is entire in $s$ because the integrand vanishes for $t<1/2$. Character orthogonality yields

$$
 A_q(s)=\frac{q^s}{\varphi(q)}
 \sum_{\chi\bmod q}-\frac{L'}{L}(s,\chi)+E_q(s)
$$

with $E_q$ holomorphic on $\Re s>1/2$. Replacing $(p-1)^{-s}$ by $p^{-s}$ contributes a locally normally convergent series there, by the bound $O_K(p^{-\Re s-1})$ on compact sets. The removed prime powers converge absolutely there as well.

Consequently $F(s)=\int_1^\infty G(t)t^{-s-2}\,dt$ has meromorphic continuation to $\Re s>1/2$. The added term has its only pole at $1/2$. The factor $4-2^{s+1}$ kills the principal pole at 1 and has no zeros in $1/2<\Re s<1$. Every real pole in $(1/2,1)$ would have **negative residue**. Indeed $-L'/L$ contributes minus the multiplicity at a zero and the remaining real factors are positive.

If the abscissa of convergence $\alpha$ were greater than $1/2$, it would be at most 1 and a real singularity by Landau's theorem. For clarity, substitute $t=e^v$ to obtain a Laplace integral with nonnegative density. If the transform extended through $\alpha$, its Taylor expansion around a nearby real point to the right would converge at some point to the left of $\alpha$. Expanding in the leftward displacement gives nonnegative integrands term by term, so monotone convergence would give convergence there, a contradiction. Meromorphicity makes the singularity a pole. It cannot be at 1, and a negative residue would force $F(s)<0$ for real $s$ just to its right. This contradicts $G\ge0$.

Thus $F$ is holomorphic throughout $\Re s>1/2$. A zero anywhere in the right half of the open critical strip would give a pole, since all multiplicities enter with the same sign and the common prefactor is nonzero. All primitive characters occur at some modulus $q\ge2$, including the zeta case through modulus 2. The functional equation supplies the opposite half of the strip. This proves GRH.

## 3. Why GRH implies (1)

The estimates below keep the shift as small as $nq$. All logarithms are natural unless a base is shown.

Define the smoothed prime sum and the discarded prime-power sum by

$$
 R_q(y)=\sum_{p\equiv1\ (q)}(y-p)_+\log p,
 \quad P_q(y)=\sum_{k\ge2,\ p^k\equiv1\ (q)}(y-p^k)_+\log p .
$$

Then $q\log U_q(t)=R_q(qt+1)$. Write $\phi=\varphi(q)$ and $l=\log q$. Under GRH we will use

$$
\tag{2}
 \left|R_q(y)+P_q(y)-\frac{y^2}{2\phi}\right|
 \le y^{3/2}\bigl(Z_q+E(q,y)\bigr),\quad y\ge8,
$$

$$
 E(q,y)=\frac{7+3l+(1+l/\log 2)\log y}{\sqrt y}
              +\frac{26+l}{y},
 \qquad
 Z_2=0.30,\qquad Z_q=l-1.414+\frac{3-l}{\phi}\quad(q\ge3).
$$

### 3.1. The zero sum in (2)

For a character modulo $q$ let $\chi^*$ be its inducing primitive character of conductor $f$, let $a$ be its parity in $\{0,1\}$, and put $\delta=1$ for $f=1$, zero otherwise. Use the entire order-one completion

$$
 H(s)=[s(s-1)]^\delta(f/\pi)^{(s+a)/2}\Gamma((s+a)/2)L(s,\chi^*).
$$

The functional equation and Hadamard product give

$$
 \Re\frac{H'}H(2)=\sum_\rho\Re\frac1{2-\rho}.
$$

To see the cancellation of the real constant in the logarithmic derivative, evaluate its real part at a regular point on the critical line. The completed function has constant phase there up to sign, and on GRH every $1/(s-\rho)$ there is purely imaginary. All zeros in this argument are counted with multiplicity. For $\rho=1/2+i\gamma$ we have $|2-\rho|=|1+\rho|\le3|\rho|$. Hence

$$
 S_\chi:=\sum_\rho\frac1{|\rho(\rho+1)|}
 \le 2\Re\frac{H'}H(2)
 =3\delta+\log(f/\pi)+\psi((2+a)/2)+2\Re\frac{L'}L(2,\chi^*),
$$

where $\psi=\Gamma'/\Gamma$. For $q\ge3$ parity is evenly split, giving mean digamma value $1-\gamma_E-\log 2$. The mean of $\log f$ is at most $(1-1/\phi)l$ since the principal character has conductor 1.

The mean primitive $L'/L$ at 2 is nonpositive. For each prime power $p^k$, if $p\nmid q$ this follows from character orthogonality. If $p\mid q$, the only nonzero primitive values come from the characters trivial on the entire $p$-primary factor of the unit group. Their sum at $p^k$ is the orthogonality sum for all characters modulo $q/p^{v_p(q)}$, hence nonnegative. The Euler expansion of $L'/L$ has a minus sign. Since $\log\pi+\gamma_E+\log2-1>1.414$, this proves the claimed average bound $Z_q$.

For $q=2$ only zeta occurs, and $3-\log\pi-\gamma_E+2\zeta'(2)/\zeta(2)<0.30$. Useful elementary bounds here and below are $0.50<-\zeta'(2)/\zeta(2)<0.58$, obtained by summing $\log m/m^2$ through 20, bounding the tail by the integrals starting at 21 and 20, and dividing by $\pi^2/6$. The same formulas give $S_\chi\le l+0.1$ individually and $|H'/H(2)|\le1.5+l/2$.

### 3.2. Contour estimate and imprimitive correction

The once-integrated Perron identity for $\chi^*$ is

$$
 \sum_{m\le y}\Lambda(m)\chi^*(m)(y-m)=
 \frac1{2\pi i}\int_{(2)}-\frac{L'}{L}(s,\chi^*)\frac{y^{s+1}}{s(s+1)}\,ds.
$$

Shift to $\Re s=-1/2$. This uses the standard unit-interval zero count and local partial fraction estimate for fixed primitive Dirichlet $L$-functions. In each interval of heights $[T,T+1]$ one can avoid the $O_f(\log T)$ nearby zero ordinates by distances $\gg_f 1/\log T$. There the horizontal logarithmic derivative is $O_f(\log^2 T)$ uniformly in this strip. The kernel decays quadratically, so both horizontal integrals tend to zero along such heights. The pole and nontrivial zeros give

$$
 \delta y^2/2-\sum_\rho\frac{y^{\rho+1}}{\rho(\rho+1)}.
$$

At zero, write $-L'/L=k/s+B+O(s)$ with $k=\delta-\mathbf1_{a=0}$. The difference of the Hadamard logarithmic derivatives at 0 and 2 gives $|H'/H(0)|\le1.5+l/2+2S_\chi$. In

$$
 -L'/L=-H'/H+\delta(1/s+1/(s-1))+\tfrac12\log(f/\pi)+\tfrac12\psi((s+a)/2)
$$

the finite gamma contribution at zero is $-\gamma_E/2$ or $-\gamma_E/2-\log 2$. Thus $|B|\le6+3l$. The residue at zero has magnitude at most $y(7+3l+\log y)$.

On $s=-1/2+it$, the functional equation bounds $|L'/L(s)|$ by $l+22+2\log(2+|t|)$. Here are details for the constants. The dual Euler series at real part $3/2$ is bounded by $\sum_{m\ge2}(\log m)m^{-3/2}<5$ by integral comparison. Each of the two digamma arguments has real part in $\{-1/4,1/4,3/4,5/4\}$ and imaginary part $\pm t/2$. Shift once by the recurrence at a cost at most 4. In the series for $\psi(z)=-\gamma_E+\sum_{k\ge0}(1/(k+1)-1/(k+z))$ at the shifted argument, split at $N=\lceil 2+|t|\rceil$. The first part is bounded by $1+4/3+2\log N$ and the tail by $2|z-1|/N\le2$. Thus each digamma costs at most $15+2\log(2+|t|)$, with coefficient $1/2$.

Since $|s(s+1)|=t^2+1/4$, integration against $dt/(2\pi(t^2+1/4))$, a probability measure with mean $\sqrt{|t|}$ equal to 1, gives a remainder at most $\sqrt y(26+l)$. Use $\log(2+|t|)\le\log 2+\sqrt{|t|}$.

Passing from $\chi^*$ to $\chi$ removes prime powers at primes dividing $q$ at cost at most $y(l/\log 2)\log y$. Averaging over all characters now selects the class 1. One principal character contributes the main term. Together these bounds prove (2).

### 3.3. Removing the higher powers

Write $\Psi(t)=\sum_{m\le t}\Lambda(m)$ and $\theta(t)=\sum_{p\le t}\log p$. The elementary estimate $\Psi(t)\le t\log4$ follows by induction. For $2m$ bound the increment from $m$ by $\log\binom{2m}{m}\le 2m\log 2$. For $2m+1$ bound the increment from $m+1$ by $\log\binom{2m+1}{m}\le2m\log2$ using the two equal central coefficients. The divisibility in both bounds follows from the factorial valuation formula.

Even exponents are covered by $\Psi(\sqrt t)$, exponent 3 by $\Psi(t^{1/3})$, and odd exponents $j\ge5$ by summing $\Psi(t^{1/j})$. With $h=\log_2 t\ge5$, the last group has at most $(h-3)/2$ terms and $((h-3)/2)2^{-2h/15}<1.51$ by differentiation. Consequently

$$
 \Psi(t)-\theta(t)\le 1.387\sqrt t+3.5t^{1/3}.
$$

For $0\le t<32$ the last group is empty. Integrating gives $P_q(y)\le (2/3)1.387 y^{3/2}+(3/4)3.5 y^{4/3}$.

### 3.4. The comparison and its finite certificate

When $n\le q$, (1) follows immediately by monotonicity. Otherwise put

$$
 Y=qn(n+q),\qquad X=2qn^2,\qquad y=Y+1,\qquad x=X+1.
$$

Now $y<x<2y$. By (2), after dividing $4R_q(y)-R_q(x)$ by $4y^{3/2}+x^{3/2}$, a sufficient condition for nonnegativity is

$$
\tag{3}
 \frac{M_0}{\phi}-Z_q\ \ge\ E(q,Y)+0.555+1.575Y^{-1/6},
 \qquad M_0=\frac{4Y^2-X^2}{2(4Y^{3/2}+X^{3/2})}.
$$

Indeed $E$ decreases in its second argument here. Since $P_q$ is increasing, the power loss is at most $3P_q(y)/(5y^{3/2})$. Adding 1 to both $Y,X$ increases the main term ratio since it increases $\sqrt Y$ and decreases $X/Y$. For $z=q/n\in(0,1)$,

$$
 M_0=q^{3/2}\frac{4(1+z/2)}{4(1+z)^{3/2}+2^{3/2}}
 \ge (3\sqrt2/10) q^{3/2}.
$$

The fraction decreases in $z$ by differentiation, hence $M_0$ increases with $n$ at fixed $q$.

**Large moduli.** For $q\ge100$, $3-l<0$. The left side of (3) is at least $0.424\sqrt q-\log q+1.414>1.04$, increasing on this range. The right side at $Y\ge2q^3$ is below $0.79$. Indeed after replacing $Y$ by $2q^3$ the terms decrease for $q\ge100$ by differentiation, and the bound at 100 is below $0.789$.

**Small moduli and large indices.** For $2\le q<100$ and $n\ge256$, it suffices to check (3) at $n=256$. For $q=2$ use $M_0-0.30$. For $q\ge3$ the check first verifies $M_0>2$, so $M_0-3+l>0$ and $\phi\le q-1$ gives the lower bound

$$
 \frac{M_0-3-(q-2)l}{q-1}+1.414.
$$

The routine `analytic()` uses directed fixed-point integer bounds scaled by $10^{12}$. Roots are bounded by integer bisection. To bound $\log x$ from above, divide out a power of 2, put $v=(u-1)/(u+1)$ for the remaining $1\le u<2$, and use $2\sum_{j=1,3,\ldots,25}v^j/j$. The remaining tail is below $10^{-12}$ since $v\le1/3$. The routine rounds up each term, uses $0.693147<\log 2<0.693148$, and subtracts a final unit where signed division might truncate toward zero. The least certified margin over the 98 moduli is $0.024801876465$ at $q=3$.

**Small moduli and small indices.** The routine `products()` checks all 20,041 pairs $2\le q<100$, $q<n\le255$, including both parities. It sieves through $99\cdot2\cdot255^2+1$. For each prime it bounds $B\log_2 p$ with integers, where $B=1024$. Write $e=\lfloor\log_2p\rfloor$ and $i=\lfloor Bp/2^e\rfloor-B$. With $b_i=\operatorname{bitlength}((B+i)^B)-1-10B$, the interval is

$$
 [eB+b_i,\ eB+b_{i+1}+1].
$$

One cumulative sum tracks prime weights. A second sum, taken before including the next prime, gives the triangular weights $t-j$. Four times the lower bound at $n(n+q)$ minus the upper bound at $2n^2$ has minimum 597,114 at $(2,3)$. These are exact integer calculations. In the numeric arrays even $4\cdot24577\cdot130050^2/2<2^{53}$ and all bin divisions are by powers of two. The large powers for bit lengths use arbitrary-precision integers.

This completes the GRH implication. The finite computations certify only the indicated bounded ranges. They supply no evidence that the infinite search will terminate or run forever.

## 4. Why this is the same search

The old and new tables implement the same sequence of integer comparisons on blank input. The comparison at each pair has the same two values, the same strict stopping rule and the same successor pair on success. Consequently they agree about the first failing pair if there is one. The number of individual head moves between comparisons can differ.

The CSV has 149 rows, one for each working state. For scanned bit $b$ take the three fields `write_b`, `move_b`, `next_b`. State 0 on a blank writes 1, moves left and enters state 1. No program, oracle or auxiliary symbols are supplied on the tape.

### 4.1. Layout and shared operations

The register order from left to right is

$$
 r,\ x,\ y,\ a,\ h,\ n,\ b,\ p,\ [d].
$$

Each value $v$ is a run of $v+1$ ones. Neighboring runs have a single zero between them. The rest of the two-way tape is blank. The register $b$ is named `q` in the source. It stores $q-1$, making its **physical length exactly the modulus**. Once a candidate is built, $p$ stores $qj$ and its length is the integer $P=qj+1$ to be tested. The block $d$ exists only during prime exponentiation. An absent $d$ has logical value zero.

The most useful saving is that one binary routine at **state 49** now performs three jobs. It copies the modulus in pass setup, copies it again to advance a candidate, and adds a prime factor during multiplication. The same state also removes a candidate bit in trial division. The old copy counter $c$ is gone. These changes alter the partial controller before any state identifications.

| Source operation | Packed entry | Effect or branch |
|---|---:|---|
| `next` | 22 | Advance to the next pair |
| `prep` | 0 | Distribute $n$ into $h,p$ |
| `pass` | 40 | Select ordinary or final pass |
| `final` | 2 | Save the first product and seed the second |
| `double` | 7 | Return $h$ to $n$ and add it to $p$ |
| `mk`, `restore` | 8, 13 | Build the index bound $a$ |
| `candidate` | 79 | Decrease $a$ or end the pass |
| `copyQ`, `copyP` | 49 | Add the length of the penultimate run to the last run |
| `primeTest` | 23 | Test $P$ by trial division |
| `power`, `mul`, `prod` | 54, 42, 4 | Multiply $x$ by $P$ once per exponent unit |
| `end`, `flag` | 121, 135 | Clear $p$, then repeat or compare |

A packed state can have more than one role. In particular state 0 starts the printer on a zero and enters preparation on a one. The entry head position and tape are part of each operation's specification.

### 4.2. Exact order of the pairs

The printer sets $r=4,x=1,n=1$ and all other registers to zero, with $d$ absent. This is a preparatory configuration. At `next`, if $n>0$ the machine subtracts one from $n$ and adds one to $b$. Thus its first evaluated pair is $(q,n)=(2,0)$.

If $n=0$, let $Q=b+1$ be the old modulus. Since $p=0$, the last three runs are

$$
 1\,0\,1^Q\,0\,1.
$$

The zero branch fills the separator before the old $Q$-run. It scans that run, fills the separator after it and erases the preceding one. It crosses the resulting two ones and writes a new marker beyond a zero. The suffix becomes

$$
 1^{Q+1}\,0\,11\,0\,1.
$$

This sets $n=Q,b=1,p=0$, precisely the first pair $(2,Q)$ of the next even diagonal. The machine therefore visits $(2,0),(2,2),(3,1),(4,0),(2,4),\ldots$ in the original order. This calculation also explains why the printer must seed $n$ with 1 after the change in the modulus representation.

### 4.3. Passes and products

Let $N$ be the index of the current pair. On first entering `prep` for a pass, $a=h=p=0$. Each unit of $n$ is transferred into both $h$ and $p$. At `pass` we have $n=0,h=p=N$.

- For $r>0$, decrement $r$ and add the physical length $q$ of $b$ to $p$. Since $n=0$, the shared copy returns to `restore`, which transfers $h$ to $n$. The result is $n=N,h=0,p=N+q$.
- For $r=0$, the old $y$ is zero. Save the previous $x$ in $y$ with an extra unit and set $x=1$. Transfer $h$ into both $n$ and $p$. The result is $n=N,h=0,p=2N$.

At `mk`, each unit of $p$ is spent adding $N$ to $a$ by transferring $n$ to $h$ and $a$, then restoring $n$ from $h$. Hence at `candidate` the counters satisfy $n=N,h=p=0$ and

$$
 a=T=\begin{cases}N(N+q)&\text{on an ordinary pass},\\2N^2&\text{on the final pass}.\end{cases}
$$

For $j=1,\ldots,T$, decrement $a$ and add $q$ to $p$. At this copy exit, $n=N>0$ because $T>0$, and $h=0$. This selects `primeTest`. Now $p=qj$ and $a=T-j$. If $T=0$, no candidate is tested.

A composite returns directly to `candidate`. A prime makes a singleton $d$ and enters `power`. For each remaining unit of $a$, transfer one to $h$ and run `mul`. Each unit removed from $x$ causes the same copy routine to add $P=p+1$ to $d$. When $x=0$, transfer $d$ back to $x$ and repeat. The net effect of this inner loop is $x\gets Px$, with $d$ again zero.

When $a=0$, the machine restores the exponent in one sweep. It joins the $a,h$ runs and erases the penultimate bit of the combined run, changing $1\,0\,1^{h+1}$ to $1^{h+1}\,0\,1$. It then removes the last singleton $d$ and resumes `candidate`. This works also for $h=0$. Thus the prime contributes exactly $P^{T-j}$, and the pass multiplies the incoming $x$ by $U_q(T)$.

At `end` the machine clears $p$. For $y=0$ it returns to `prep`. The initial four ordinary passes therefore give $Y=U_q(N(N+q))^4$. The fifth saves $Y$ and calculates $X=U_q(2N^2)$. The positive comparison branch has $r=0,x=X,y=Y+1$.

### 4.4. One copying routine, three destinations

The last two physical runs have lengths $S$ and $D$ with $S,D\ge1$. The head starts on the last bit of the source. The routine implements

$$
 0\,1^S\,0\,1^D\,0^\infty
 \longmapsto 0\,1^S\,0\,1^{D+S}\,0^\infty.
$$

After $k$ nonfinal bits, $0<k<S$, the suffix is $0\,1^{S-k}\,0^{k+1}\,1^{D+k}\,0^\infty$. The head is on the penultimate zero of the gap in `pop`. The first step and later steps erase the rightmost source bit and inspect its left neighbor. If that neighbor is a one, `advance` crosses the gap and `scan` appends one to the destination. The blank tail selects the return through `tick`, `zap`, `jmp` and `back`.

On erasing the last source bit the left neighbor is zero. The routine fills the gap from the left and reopens its last cell as the separator, restoring $S$ ones. The states `test` and `finish` append two ones to the destination. The blank seen at `result` selects `trim`, which erases the second. This adds exactly the last required unit and leaves the head on the last destination bit. The proof includes $S=1$. Each copying step decreases the source remaining, so the routine terminates.

The return route is determined by probing the second and, when needed, third runs to the left of the destination. The first probe tests whether the run is a singleton. The second probe is made only if the first run tested was longer.

| Use | Destination | Two runs left | Three runs left | Return |
|---|---|---|---|---|
| Pass setup | $p$ | $n=0$ | Unused | `restore` |
| Candidate | $p$ | $n=N>0$ | $h=0$ | `primeTest` |
| Multiplication | $d$ | $b=q-1>0$ | $n=N>0$ | `mul` |

This is why the order $a,h,n,b,p,[d]$ matters. The last row is reached only after a candidate exists. Its probe cannot select either other return.

### 4.5. Trial division in the same code

At entry the rightmost run has length $P=qj+1\ge3$, followed only by blanks. The first proposed divisor is $m=2$. At each visit to the state `back` in division mode the suffix is

$$
 0\,1^{P-k+1}\,0^k\,1^s\,0\,1^{m-s}\,0\,1\,w\,0^\infty,
 \qquad s=1+((k-1)\bmod m),\quad w=\mathbf 1_{k>m}.
$$

Here $1\le k\le P$ and the head is on the last bit of $1^s$. The two flag cells read $10$ in the first group and $11$ after the first wrap. In copy mode the corresponding tail is blank. The initial sweep constructs the displayed form for $k=s=1,m=2$.

The states `back` and `pop` sweep left, erase the rightmost remaining bit of the candidate and test its left neighbor.

- If $k<P$, that neighbor is a one. The gap widens by one. The routine fills the marker after $1^s$. When $s<m$, it erases the following bit and returns at $s+1$ without changing $w$. When $s=m$, the following bit is zero. The first flag bit selects wrapping, which sets $w=1$ and returns the marker to $s=1$. Both cases advance $k$ by one.
- If $k=P$, the neighbor is a zero. The restore sweep recovers $P$ ones and reopens the separator after them. The marker is filled. A one following the marker means $s<m$, so the remainder is nonzero. Since $m\le P$ and $m=P$ would be exact, this implies $P>m$ and the flag must be $11$. The routine grows the divisor field by one, resets the flag to $10$ and restarts at $k=s=1$.
- Otherwise $s=m$, so $m$ divides $P$. The second flag bit is zero precisely when $P\le m$. The first exact divisor cannot exceed $P$, so the zero bit means $m=P$ and $P$ is prime. A one means a proper divisor. The exit erases the trial field and the flags. Only the prime exit writes a singleton for $d$.

The last step uses the separator after the divisor field as temporary storage. The state `finish` fills it, so the cleanup can erase the joined field with one leftward sweep. The extra bit is removed by `trim` in copy mode. At both division exits the head is on the zero immediately following the restored $P$ ones.

For each $m$ the count $k$ reaches $P$ in finitely many advances. Each restart increases $m$ and the trial $m=P$ is exact. Each intermediate sweep crosses only a finite field. Thus the primality branch terminates on every input reached by the program.

### 4.6. Saving, comparison and reset

At `final`, $r=y=0$. For old $x=B$, the first three runs change from $1\,0\,1^{B+1}\,0\,1$ to $1\,0\,11\,0\,1^{B+2}$. The routine fills the separators on both sides of $x$, splits off the first two bits, and writes a new singleton for $r$ on the left. This realizes $x=1,y=B+1$ with the other registers unchanged.

On entry to state 135 the head is on the first bit of $y$. State 141 tests the following cell. A zero returns to preparation. On a one the head returns to the first bit in state 144. The initial prefix on this positive branch is

$$
 1\,0\,1^{X+1}\,0\,1^{Y+2}.
$$

State 144 erases the leftmost remaining bit of the right run. State 145 halts if the following cell is zero. Otherwise state 142 crosses the gap to the left and erases the rightmost remaining bit of the left run. State 143 checks whether any bit of that run remains.

After $k$ complete cancellations the lengths are $X+1-k$ and $Y+2-k$. A new deletion on the right is possible exactly while the left length is positive. Thus the machine halts exactly if

$$
 X+1\ge Y+2\quad\Longleftrightarrow\quad X>Y.
$$

In particular equality passes with one surviving bit on the right. When the left run disappears, state 136 erases the old singleton $r$, state 146 crosses the gap and state 10 finishes clearing the right run. The printer restores $r=4,x=1,y=0$ before the untouched suffix beginning at $a$ and returns to `next`.

The loops that transfer counters spend one source unit per iteration. The outer loops spend one pass, candidate or exponent unit at a time. The copying, division and comparison arguments prove termination of their subroutines. Every pair therefore finishes in finite time unless the machine halts there. Induction over the ordered pairs now proves equality of the first failing pair for the 149- and 198-state machines, including the case that neither has one. Sections 1–3 give the Dirichlet GRH equivalence.

### 4.7. What the checker proves

The standalone source has 27 occupied instruction addresses. Some are whole operations with specialized binary code. A standard increment grows a run by one and shifts the blocks on one side. A decrement probes the second bit from a specified end. For adjacent transfers, moving a single separator performs the decrement and increment together. When seeking a tape boundary the code uses the first double zero outside the counter encoding. These seeks are used only when there are no internal double zeros on the path.

The checker builds partial rows and uses the specified identifications together with their forced successor matches. It then groups equal futures and combines compatible rows. For each defined action of every original row, it checks that the packed row writes the same bit, moves in the same direction and has the image of the specified target. The output table is complete, with 149 states reachable in its directed graph. Graph reachability alone does not establish a visit on the blank tape.

The general symbolic proof represents each unbounded run by a word variable. It crosses a variable in a single step only when a self-loop justifies the traversal by induction on its length. Otherwise it splits into length zero or one bit plus a fresh residual. It checks all resulting exit words, head positions and destinations. The special word proof for division and copying preserves the length of a run when it changes the case of its letter. The comparison graph is checked against Section 4.6 and reset is checked on arbitrary residual suffixes. A separate sign calculation overapproximates the source program and checks the zero and positivity conditions used by the operations. The value identities and loop invariants are supplied in Sections 4.2–4.6.

| Check | Result |
|---|---:|
| Partial states before packing | 261 |
| Specified transitions checked and covered | 432 of 432 |
| General symbolic entry cases | 37 |
| Terminal branches of the general symbolic check | 1,687 |
| Division cases | 14 |
| Copy cases | 4 for each of 2 entries |
| Instruction and sign combinations checked | 366 |
| Working states and total binary actions | 149 and 298 |
| Halting actions | 1 |

A path that exceeds the symbolic checker's limit is rejected. This limit places no upper bound on the represented run lengths. The finite certificates and these checks are reproducible computations. The overall proof has not been checked by a proof assistant.

## 5. Minimum under direct state identification

For this section fix the 261 partial rows produced by `compile()`. A quotient assigns each raw state a single packed state. For every specified raw transition the write bit and direction must be preserved, and the next state must be the image of the raw target, with halt preserved. Unspecified inputs impose no condition.

**The least size of such a quotient is exactly 149.** This statement concerns the fixed partial graph. It does not cover splitting a state by history, changing the register program, or exploiting additional constraints on reachable tapes.

The upper bound is the supplied table. For the lower bound, `controllerMinimum()` first marks incompatible pairs. Differing outputs or halt status on a jointly defined input force different states. A pair whose successors on that input have already been separated must also be separated. Propagating these rules gives 147 chosen representatives with all 10,731 pairs incompatible.

To exclude 148, keep a list of representatives required to stay distinct. Initially these are the 147 chosen rows. For an unassigned block, every possible quotient must place it with one of those representatives or in a previously unnamed class. Try each compatible representative. Each identification forces all jointly specified successor pairs to agree, recursively. Reject an output conflict, a halt conflict, or a collision of distinct representatives. If a class is still available, also try declaring the block a fresh representative. One such branch suffices because the unnamed classes are interchangeable.

Each recursive step reduces the number of unassigned blocks. The selection heuristic changes only which block is considered next. The search exhausts all possibilities at size 148 in 319 recursive calls with 40 dead ends. A separate positive search succeeds at 149. This verifies the lower bound for direct identifications. It also explains why further cuts require changing the specification or the form of the implementation.

## 6. Reproduction and scope

The reduction from 198 saves 49 working states, about 24.7%. Relative to the original 299 it saves 150. The integer criterion and its proof in Sections 1–3 are retained verbatim from the 198-state note.

The standalone `Dirichlet_GRH_149.cjs` uses Node.js 20 or later with standard modules. Its default action reconstructs the table, checks the adjacent `Dirichlet_GRH_149.csv` when present, and verifies the symbolic, packing and arithmetic certificates. Its `--csv` option emits the complete table. It does not run the infinite search.

The result gives a constructive upper bound for this mathematical target. In particular a known value of the binary blank-tape Busy Beaver step function $S(149)$ would suffice to decide this instance. No value of $S(149)$, global state minimum, or truth value of GRH follows from the construction alone.
