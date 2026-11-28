# Equal parameter counts do not restore shift log-concavity

Unrefereed, AI-assisted. **PROVED** labels the argument below.

## Theorem

Fix any real $u\ge1$. Set $m=u+3/2$, $t=m/(m+1)$, and choose any
positive integer $r$ such that
$$
  \left(1+\frac{1}{4m(m+1)}\right)^r>9 .
$$
In the shifted gamma series of Kalmykov and Karp, take $r$ numerator
parameters equal to $2$, $r$ denominator parameters equal to $1$,
and $x=t^r$. All hypotheses of the equal-length question hold, and
$$
 f(u+1/2;x)^2 < f(u;x)f(u+1;x).
$$
For every $u$ all sufficiently large $r$ satisfy the displayed
condition. At $u=1$, the refined estimate below gives the strict reversal
for every $r\ge50$. For the same parameters, the linear Taylor coefficient
of the Turánian is negative exactly when $r\ge23$.

## Proof

For $0\le j\le r$, the elementary symmetric functions are
$e_j(a)=\binom rj2^j$ and $e_j(b)=\binom rj$. Their ratio
$e_j(b)/e_j(a)=2^{-j}$ decreases with $j$, as required by (13).
All parameters are positive, both vectors have length $r$, and $x>0$.

The recurrence $\Gamma(z+1)=z\Gamma(z)$ gives
$$
 f(s;x)=\sum_{k\ge0}(s+1+k)^r\,\frac{x^k}{k!}.
$$
For any $s\ge1$ and fixed $x>0$, consecutive terms have ratio
$x(1+1/(s+1+k))^r/(k+1)$, which tends to zero. These are convergent
positive series.

The base ratio of the $k=1$ and $k=0$ terms is $(s+2)t/(s+1)$.
It decreases with $s$ and equals one at the middle shift $s=u+1/2$.
Thus the $k=1$ term is larger on the left and the $k=0$ term is larger
on the right. At the midpoint the $k$-th numerator is $h_k^r$ with
$h_k=(m+k)t^k$. The inequality
$$
   (m+k+1)t\le m+k
$$
follows after multiplying by $m+1$, since the right side then exceeds
the left by $k$. Induction gives $(m+k)t^k\le m$ for every $k$.
Consequently $f(u+1/2;x)\le e\,m^r$. Here $e<3$, since
$k!\ge2^{k-1}$ for $k\ge2$, strictly for $k\ge3$, and the
geometric majorant for the terms with $k\ge2$ sums to $1$.

At the left endpoint keep the term $k=1$. At the right endpoint keep
the term $k=0$. Positivity of all the other terms gives
$$
 f(u;x)\ge ((m+1/2)t)^r,\qquad f(u+1;x)\ge(m+1/2)^r.
$$
Their product divided by $m^{2r}$ is bounded below by
$$
 \left(\frac{(m+1/2)^2}{m(m+1)}\right)^r
 =\left(1+\frac1{4m(m+1)}\right)^r .
$$
By hypothesis this exceeds $9>e^2$, proving the strict reversal.
The base exceeds $1$, so its powers exceed $9$ for all sufficiently
large $r$.

The equality $h_0=h_1=m$ gives a sharper bound. For $k\ge2$,
$h_k\le h_2=m\rho$, where $\rho=m(m+2)/(m+1)^2=1-(m+1)^{-2}$.
The factorial weights in this tail sum to $e-2<1$, so
$$
  2\le \frac{f(u+1/2;t^r)}{m^r}
  \le 2+(e-2)\rho^r \le 2+\rho^r .
$$
In particular the ratio converges to $2$ for each fixed $u$. At $u=1$,
$t=5/7$, $\rho=45/49$ and the endpoint base is $36/35$. The exact
inequality $(2+(45/49)^{50})^2<(36/35)^{50}$ persists for all $r\ge50$
by monotonicity of both powers in opposite directions. With $\mu=u$
and $\alpha=\beta=1/2$, this is the strict reversal in equation (9). ∎

## Coefficient corollary

**PROVED.** Set $D_u(x)=f(u+1/2;x)^2-f(u;x)f(u+1;x)$.
The ratio test above also gives absolute convergence for complex $x$
after replacing $x$ by its modulus. Thus $D_u$ is entire, and its Taylor
coefficients are the Cauchy product differences of the defining series.
At any positive argument where $D_u(x)<0$, at least one coefficient is
negative, since a convergent sum of nonnegative terms is nonnegative.

At $u=1$ the offending degree can be exhibited directly. The first two
coefficients of $f(s;x)$ are $(s+1)^r$ and $(s+2)^r$. Multiplying the
three series through degree one gives
$$
  [x]D_1(x)=2(5/2)^r(7/2)^r-2^r4^r-3^r3^r
           =2(35/4)^r-8^r-9^r .
$$
Divide by the positive factor $(35/4)^r$ to obtain $2-S(r)$, where
$S(t)=(32/35)^t+(36/35)^t$. Each summand is the exponential of a
linear function, so $S$ is convex on $\mathbb R$. We have $S(0)=2$.
Exact integer arithmetic gives
$$
  32^{22}+36^{22}<2\cdot35^{22},\qquad
  32^{23}+36^{23}>2\cdot35^{23}.
$$
The chord from $0$ to $22$ bounds $S(r)$ by $2$ for $0\le r\le22$.
If $S(r)\le2$ for any $r\ge23$, the chord from $0$ to $r$ would
give $S(23)\le2$, contrary to the second comparison.
The additional coefficient hypothesis $\alpha\le\beta+1$ holds at
$\alpha=\beta=1/2$. This disproves coefficientwise nonnegativity for
equal lengths. Theorem 3 assumes an integer $\alpha$, while these
witnesses address the real shifts allowed by Conjecture 1. ∎

## Independent exact check

**PROVED.** For $P(k)=(s+1+k)^r$, expand in the binomial basis as
$P(k)=\sum_{j=0}^r\binom{k}{j}\Delta^jP(0)$, where
$\Delta P(k)=P(k+1)-P(k)$. The coefficients follow from
$\Delta\binom{k}{j}=\binom{k}{j-1}$ by evaluating successive
differences at $k=0$. The binomial polynomials form a basis because
they have distinct degrees $0,\ldots,r$ with nonzero leading coefficients.
The identity
$\sum_{k\ge j}\binom{k}{j}x^k/k!=e^xx^j/j!$
now gives
$$
  e^{-x} f(s;x)=\sum_{j=0}^r\frac{x^j}{j!}\Delta^jP(0).
$$
Thus the full midpoint comparison is an exact rational calculation
after canceling $e^{2x}>0$.

**COMPUTER-CHECKED.** With $x=(5/7)^r$, exact arithmetic puts
$f(3/2;x)^2/(f(1;x)f(2;x))$ strictly between $842/1000$ and $843/1000$
at $r=50$, and between $406/1000$ and $407/1000$ at $r=80$.
At $r=22$ and $r=23$, direct Cauchy multiplication agrees with the
displayed formula and checks the positive and negative signs, respectively.
The script also checks the symmetric-function chain directly, implements
the gamma-ratio coefficients at integer parameter gaps, and reproduces
rational specializations of Examples 1–4 of the source.
