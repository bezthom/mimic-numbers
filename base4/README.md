# How many even numbers take exactly h steps to reach 2?

**Project initiated by Thomas Bezabeh** · 18 December 2026  
ChatGPT developed the argument, wrote the Lean proof and both programs, ran the checks and drafted this note. No independent human review or claim of priority.

## Try it with 6

Write 6 in base four. It is 12 because it equals 1 × 4 + 2. Now keep the digits and change the weight of the first one from 4 to 2. That gives 1 × 2 + 2 = 4. Repeat with 4, written as 10 in base four, to get 2. Stop the first time you reach 2.

Exactly **three** starting numbers take two steps. They are 6, 8 and 16. Exactly **570** take four steps. The question is how fast these counts grow.

This is the base-4, divisor-2 case of [Open Problem Garden 36961](https://www.openproblemgarden.org/op/distribution_and_upper_bound_of_mimic_numbers). The [2017 Pomona College project](https://www.pomona.edu/academics/departments/mathematics-statistics/research) by Matthew Patterson, Jacob Fontana and Oscar Galindo, advised by Ami Radunskaya, described work on precisely this kind of counting function. Their public abstract leaves the details open. This note gives a quantitative result for one choice of parameters.

## Theorem

Let $f(0)=0$ and $f(4q+d)=2f(q)+d$ for $0\le d<4$. Let $N_h$ count all positive even integers whose first visit to 2 takes exactly $h$ steps, including $N_0=1$. The largest such integer is $B_h=2^{2^h}$. Put $m=\lfloor h/2\rfloor$. For all $h\ge4$,

$$
\frac{B_h}{B_m^9} \le N_h \le \frac{3B_h}{B_m}.
$$

The count grows without bound, even though its share of the positive even integers up to the largest case tends to zero. Indeed, that share is $2N_h/B_h\le 6/B_m$. Taking base-two logarithms gives

$$
2^m - \log_2 3 \le 2^h-\log_2 N_h \le 9\cdot 2^m.
$$

So the gap between the two logarithms has order $2^{h/2}$. The constants need not be optimal. This compares each level with its own maximum. It gives no general law for other bases, divisors or arbitrary cutoffs.

## Proof

**1. Reverse a step.** Every positive even input reaches 2, since the map preserves parity and positivity and strictly decreases inputs at least 4. Each target $t$ has exactly $\lfloor t/2\rfloor+1$ preimages. Write each base-four digit as $x_i+2y_i$ with both bits in $\{0,1\}$. The equation is then $X+2Y=t$ where $X,Y$ have binary digits $x_i,y_i$. Each choice of $Y$ from zero through $\lfloor t/2\rfloor$ determines exactly one input. The Lean proof counts the same possibilities by a last-digit recursion.

The preimages of 2 are 2 and 4. Only 4 first reaches 2 in one step. All subsequent levels are obtained by taking every preimage of the preceding level. Distinct targets have disjoint preimages.

**2. Bound a preimage.** Squaring the weighted digit sum gives $n\le f(n)^2$ since each squared digit dominates the digit and all cross terms are nonnegative. Equality holds for powers of four. Repeated squaring therefore gives the stated maximum, attained by the chain $B_h,B_{h-1},\ldots,2$.

For $P=2^k$ with $k\ge1$, if $n<P^2$ and $f(n)\le P$, then $n\le P^2/2$. Indeed, in a $k$-digit base-four expansion padded with leading zeros, a leading digit of 2 already contributes $P$. It forces every other digit to vanish, while a leading digit of 3 is impossible.

**3. Split an orbit.** Write $h=j+m$ and $t=B_m$. After $j$ steps the value is at most $t$. If it is strictly less, it is at most $t/2$ by step 2 applied to its next step (here $m\ge2$). Thus the original input is at most $(t/2)^{2^j}$.

If it equals $t$, each reverse step from a value $u\ge2$ has at most $u$ choices and each new value is at most $u^2$. Multiplying these branching bounds gives at most $t^{2^j-1}$ possibilities. Including zero as harmless overcount in the first case gives

$$
N_{j+m}\le(t/2)^{2^j}+1+t^{2^j-1}.
$$

For $j=h-m\ge m$, each of the three terms is at most $B_h/B_m$.

**4. Count enough paths back.** If a target is at least $2^{a+4}$ for an integer $a\ge0$, there are at least $2^a$ preimages. Every one is at least $2^{2a+4}$ because any number below $4^{a+2}$ maps to at most $3(2^{a+2}-1)<2^{a+4}$. At the next reverse step one can therefore replace $a$ by $2a$. Starting at $B_m$ with $a=2^m-4$ yields

$$
N_{j+m}\ge 2^{(2^j-1)(2^m-4)}.
$$

The exponent falls short of $2^h$ by $4\cdot2^j+2^m-4\le9\cdot2^m$ since $j\le m+1$. This proves the lower bound.

## Formal verification

[Main.lean](Main.lean) checks the finite inequalities for **all** heights in the stated range. The theorem `distribution` uses multiplication to avoid rounding. The logarithm and limit statements above are ordinary mathematical deductions from those inequalities.

| Lean names | What is checked |
|---|---|
| `domain`, `levelExact`, `levelUnique` | Positive even inputs are precisely those that hit 2, and the level list counts each first hit once. |
| `exactFiber`, `uniqueFiber`, `count` | The preimage list is complete, has no repeats and has the claimed length. |
| `maximum`, `lower`, `upper`, `distribution` | The endpoint, the split estimates and the uniform two-sided theorem. |

Only Lean 4.19.0 with bundled Std is needed for the proof. The axiom audit allows only propext, Classical.choice and Quot.sound. There is no native decision procedure in the proof.

## Reproducible finite checks

| Steps | Number of inputs | Largest input |
|---:|---:|---:|
| 0 | 1 | 2 |
| 1 | 1 | 4 |
| 2 | 3 | 16 |
| 3 | 18 | 256 |
| 4 | 570 | 65,536 |
| 5 | 1,526,730 | 4,294,967,296 |
| 6 | 75,375,273,442,542 | 18,446,744,073,709,551,616 |

The [table](counts.csv) is an external computation. [Python](check.py) iterates inputs up to 65,536 and builds inverse levels by interleaving bits through level 5. [C++](audit.cpp) groups every 16-digit base-four input by the images of two eight-digit halves, adding the missing endpoint separately. Both use the proved one-step count for level 6, summing $1+t/2$ over level 5. Neither enumerates all level-6 inputs.

Run the following from this directory with Lean 4.19.0, Python 3.9+, a POSIX shell and a C++17 compiler.

```sh
sh check.sh
```

The script audits the ten named theorems and compares both program outputs byte for byte with the table.

## Additional background

- Bhattacharyya, Bandyopadhyay and Maulik, [Non-primes are recursively divisible](https://emis.de/ft/39404), 2009, section 4.
- [Pomona College poster session, Pomona-4](https://www.pomona.edu/academics/departments/mathematics-statistics/departmental-news/posts/mathematics-student-poster-session-2017).
- [Left to Solve statement review](https://lefttosolve.com/p/opg-distribution-and-upper-bound-of-mimic-numbers) distinguishes finiteness of levels from describing their distribution. [The previous note](../README.md) concerns decimal digit lengths and divisor 7.
