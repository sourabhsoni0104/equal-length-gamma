# The equal-length question for shifted gamma series

Unrefereed, AI-assisted. 28 November 2026.

A Claude-assisted review supplied by the project owner suggested the
coefficient corollary and the sharper estimate at the midpoint.

**PROVED.** Equal numbers of numerator and denominator parameters do not
ensure log-concavity in the shift. For every starting shift $u\ge1$,
an explicit family violates the midpoint inequality for all sufficiently
large common lengths. At $u=1$, take every numerator parameter equal to
$2$, every denominator parameter equal to $1$, and $x=(5/7)^r$.
Then $f(3/2;x)^2<f(1;x)f(2;x)$ for every $r\ge50$. The coefficient
of $x$ in $f(3/2;x)^2-f(1;x)f(2;x)$ is $2(35/4)^r-8^r-9^r$,
which is negative exactly when $r\ge23$ in this family.

## Exact question and provenance

**GUESSED (prior prediction).** For $r\ge1$, let $a,b\in(0,\infty)^r$
and let $e_j$ denote the elementary symmetric functions with $e_0=1$.
Assume $e_j(b)/e_j(a)\le e_{j-1}(b)/e_{j-1}(a)$ for $1\le j\le r$.
Set
$$
 f(s;x)=\sum_{k\ge0}\frac{x^k}{k!}
    \prod_{i=1}^{r}\frac{\Gamma(s+k+a_i)}{\Gamma(s+k+b_i)}.
$$
Does $f(u+\alpha;x)f(u+\beta;x)\ge f(u;x)f(u+\alpha+\beta;x)$
hold for every $u\ge1,\ \alpha,\beta,x\ge0$?
When $\alpha\le\beta+1$, the coefficient clause also predicts that
every coefficient of the difference of the two sides is nonnegative.

Kalmykov and Karp posed the general inequality in arXiv:1611.06724v1,
§3, Conjecture 1, equations (9), (10), (13). The printed journal
version retains this numbering, with Theorem 3 on p. 574 and Conjecture 1
on p. 576. Theorem 3 assumes an integer shift $\alpha$ and the conjecture
allows the half-shifts used here. Each follow-up record lists $p=q$ as
open for its respective clause in the “Scope assessment” section.
The equal-length question has no separate conjecture number. The results
here settle both clauses in that setting. The global minimum lengths
over all parameter choices and a possible shift threshold depending on
a fixed length are outside its scope. No priority claim is made.
[Original statement](https://arxiv.org/pdf/1611.06724v1#page=6) ·
[Printed version](https://dmkrp.wordpress.com/wp-content/uploads/2017/12/kalmykov-karp-log-concavity-and-turan-for-generalized-hypergeometric.pdf#page=10) ·
[Function follow-up](https://www.trureturing.org/research/kalmykov-karp-pfq-conjecture-one-function/) ·
[Coefficient follow-up](https://www.trureturing.org/research/kalmykov-karp-pfq-conjecture-one-coefficients/) ·
[Literature search record](../../targets/equal-length-gamma.md)

## Proof and verification

- **PROVED.** The [written argument](PROOF.md) bounds every term of the
  middle series after the first two terms tie and uses one term from each
  endpoint series. Direct multiplication gives the linear coefficient. The same
  proof is available as [LaTeX](proof.tex) and a [typeset PDF](proof.pdf).
- **COMPUTER-CHECKED.** The [Python verifier](verify.py) first reproduces
  rational specializations of the paper's Examples 1–4. It then checks
  admissibility and the strict counterexample using finite differences and
  rational arithmetic, and checks the degree-one Cauchy product at $r=22$
  and $r=23$.
  The ratio of the midpoint square to the endpoint product lies between
  $842/1000$ and $843/1000$ at $r=50$ and between $406/1000$ and $407/1000$ at $r=80$.
  The calculation evaluates the whole series after a common factor cancels.
- **COMPUTER-CHECKED.** In the [Lean file](EqualLength.lean),
  `refutation` proves the negation of the displayed universal inequality.
  `failure_at_shift` formalizes the sufficient inequality in the theorem,
  `eventually_at_every_shift` proves eventual failure at each starting
  shift, and `family` proves the explicit family for all $r\ge50$.
  `coeff_turanian` identifies every coefficient in the formal power series
  with its finite Cauchy sum. `negative_linear_coefficient_iff` proves that
  strict negativity holds exactly when $r\ge23$. `coefficient_refutation`
  negates the full equal-length coefficient claim with the shift restriction
  included.
  The definitions use real gamma functions, elementary symmetric functions,
  infinite sums, and formal power series. The axiom reports for both
  refutations and the two function-family theorems list `propext`, `Classical.choice`, and
  `Quot.sound`. The file introduces no axioms and uses no proof placeholders.

**COMPUTER-CHECKED (replay).** Run from the repository root with Python 3
and the repository's [pinned Lean project](../../Lab/lean-toolchain).
The checks used Lean 4.36.0 and mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
python3 results/equal-length-gamma/verify.py
cd Lab
lake env lean ../results/equal-length-gamma/EqualLength.lean
```

