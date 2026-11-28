"""Exact checks for the equal-length shift problem. Python standard library."""
from fractions import Fraction as Q
from math import factorial, prod


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def rising(a, k):
    return prod((a + j for j in range(k)), start=Q(1))


def gamma_ratio(a, b, s):
    """Gamma(s+a)/Gamma(s+b) for integer-spaced arguments."""
    gap = Q(a) - Q(b)
    if gap.denominator != 1:
        raise ValueError("This exact evaluator requires an integer gap")
    n = int(gap)
    return rising(s + b, n) if n >= 0 else 1 / rising(s + a, -n)


def coefficient(a1, b1, a2, b2, s, k):
    if len(a2) != len(b2):
        raise ValueError("Expected equal-length shifted blocks")
    upper = prod((rising(z, k) for z in a1), start=Q(1))
    lower = prod((rising(z, k) for z in b1), start=Q(1))
    shifted = prod((gamma_ratio(a, b, s + k) for a, b in zip(a2, b2)), start=Q(1))
    return upper * shifted / (lower * factorial(k))


def source_examples():
    # Section 2, Examples 1--4. The block (1)/(2) has Müntz function
    # t - t^2 >= 0 on [0,1]. Its kernel is the integral of t^(s+k).
    # Section 3 condition (13) for the counterexample is checked separately.
    for s in (Q(1), Q(3, 2), Q(2)):
        for k in range(13):
            kernel = 1 / (s + k + 1)
            base = kernel / factorial(k)
            # Ex. 1, two negative top and bottom parameters in matching floors.
            top = (Q(-1, 2), Q(-1, 3))
            bottom = (Q(-3, 4), Q(-2, 3))
            expected = base * prod((top[0]+j)*(top[1]+j) /
                                   ((bottom[0]+j)*(bottom[1]+j)) for j in range(k))
            check(coefficient(top, bottom, (1,), (2,), s, k) == expected, "Example 1")
            # Ex. 2, sigma=-2. The complete series terminates at degree two.
            binomial = (1, -2, 1)[k] if k <= 2 else 0
            check(coefficient((-2,), (), (1,), (2,), s, k) == binomial*kernel, "Example 2")
            # Ex. 3, equal-length option. The integral uses exp(xt).
            check(coefficient((), (), (1,), (2,), s, k) == base, "Example 3")
            # Ex. 4, alpha=1, beta1=beta2=2.
            check(coefficient((1,), (2, 2), (1,), (2,), s, k)
                  == kernel / factorial(k+1)**2, "Example 4")
    # Full value for Example 2 at x=1/2, including the paper's convexity sign.
    vals = [sum(coefficient((-2,), (), (1,), (2,), s, k) * Q(1, 2)**k
                for k in range(3)) for s in (Q(1), Q(3, 2), Q(2))]
    check(vals[1]**2 < vals[0]*vals[2], "Example 2 log-convexity")
    print("COMPUTER-CHECKED: Section 2 Examples 1--4 with Müntz function t - t^2")


def normalized_value(y, r, x):
    # exp(-x) times sum (y+k)^r x^k/k!. The Newton coefficients of
    # the degree-r polynomial (y+k)^r are its forward differences at 0.
    values = [(y + k)**r for k in range(r+1)]
    result = Q(0)
    for j in range(r+1):
        result += values[0] * x**j / factorial(j)
        values = [b-a for a, b in zip(values, values[1:])]
    return result


def elementary(parameters):
    values = [1]
    for a in parameters:
        values = [v + a*w for v, w in zip(values + [0], [0] + values)]
    return values


def check_function(r, lower_thousandths):
    x = Q(5, 7)**r
    ea, eb = elementary((2,)*r), elementary((1,)*r)
    ratios = [Q(b, a) for a, b in zip(ea, eb)]
    check(ratios == [Q(1, 2)**j for j in range(r+1)], "condition (13)")
    for k in range(7):
        check(coefficient((), (), (2,)*r, (1,)*r, Q(3, 2), k) ==
              (Q(5, 2) + k)**r / factorial(k), "source reduction")
    left, middle, right = [normalized_value(y, r, x) for y in (Q(2), Q(5, 2), Q(3))]
    check(middle**2 < left*right, "exact full-series counterexample")
    upper = lower_thousandths + 1
    check(lower_thousandths*left*right < 1000*middle**2 < upper*left*right,
          "certified ratio interval")
    print(f"COMPUTER-CHECKED: r={r}, midpoint ratio in ({lower_thousandths}/1000,{upper}/1000)")


def check_first_coefficient(r, expected_sign):
    def c(s, k):
        return coefficient((), (), (2,)*r, (1,)*r, s, k)

    mid = Q(3, 2)
    first = sum(c(mid, j)*c(mid, 1-j) - c(Q(1), j)*c(Q(2), 1-j) for j in (0, 1))
    check(first == 2*Q(35, 4)**r - 8**r - 9**r, "degree-one Cauchy coefficient")
    check(expected_sign * first > 0, f"degree-one coefficient sign at r={r}")
    sign = "positive" if expected_sign > 0 else "negative"
    print(f"COMPUTER-CHECKED: {sign} degree-one coefficient at r={r}")


if __name__ == "__main__":
    source_examples()
    check((2 + Q(45, 49)**50)**2 < Q(36, 35)**50, "function threshold")
    check(32**22 + 36**22 < 2*35**22, "normalized sum at r=22")
    check(32**23 + 36**23 > 2*35**23, "normalized sum at r=23")
    check_first_coefficient(22, expected_sign=1)
    check_first_coefficient(23, expected_sign=-1)
    check_function(50, 842)
    check_function(80, 406)
