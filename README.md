# How far can mimic numbers vary within one digit length?

**Research note · 17 December 2026 · OPG-36961**

For positive multiples of 7 with the same number of decimal digits, the number of steps to reach 7 varies by **at most two**. All three possibilities occur together among two-digit numbers.

| Input | Successive values | Steps |
| ---: | :--- | ---: |
| 21 | 21 → 7 | 1 |
| 28 | 28 → 14 → 7 | 2 |
| 77 | 77 → 28 → 14 → 7 | 3 |

Each step reads the decimal digits at powers of 3, keeping even the digits above 2. For example, 77 becomes 7 × 3 + 7 = 28. The height h(n) is the first time the iteration reaches 7, with h(7) = 0.

The result follows from a stronger statement. If two heights differ by at least three, the input of greater height is at least **11 times** the other input. The factor 11 is exact because 77 and 7 attain it. When both inputs exceed 7, the sharp factor is **28**, attained by 588 and 21.

## 1. Inverting one step

Take integers M and b with 2 ≤ b < M and put D = M − b. Let f read the base-M digits at powers of b. Thus f(0) = 0 and

    f(Mq + d) = b f(q) + d,    0 ≤ d < M.

Let L(t) and U(t) denote the least and greatest nonnegative preimages of t. These exist because the ordinary base-b expansion gives one preimage, and a leading digit in position k contributes at least b^k. For t > 0 set

    r = max(0, ceil((t − M + 1)/b)),    s = floor(t/b).

Then L(0) = U(0) = 0 and

    L(t) = M L(r) + t − br,
    U(t) = M U(s) + t − bs.

**Proof.** Write a preimage as Mq + d. The possible values of u = f(q) are precisely the integers from r to s, with d = t − bu. All are less than t. Prove the formulas and strict increase of both maps together by strong induction. Assuming strict increase on smaller targets, the least candidate M L(u) + t − bu increases by at least M − b per unit of u. The same holds for the greatest candidate using U. This proves the two endpoint choices. As t increases from t − 1 to t, each chosen tail index stays fixed or increases by one. In the first case the output rises by one. In the second the higher digits contribute at least M more and the last digit changes by 1 − b. Both maps therefore increase strictly, starting with the step from 0 to 1. □

## 2. Exact first and last occurrences

Now suppose 2 ≤ b ≤ D, so 2D ≥ M. On positive multiples of D, f preserves divisibility because M and b agree modulo D. It is positive and strictly decreases every input at least M. The only possible positive one-digit multiple is D, so every such orbit reaches D.

Write A_h and B_h for the smallest and largest inputs of height h, now measured to D. They satisfy

    A_0 = B_0 = D,
    A_1 = 2D,                  B_1 = U(D),
    A_(h+1) = L(A_h),          B_(h+1) = U(B_h)     for h ≥ 1.

Indeed, f(2D) = b + (2D − M) = D. The fixed point D must be excluded at height one. Thereafter every preimage of a height-h input has height h + 1, and strict increase of the two inverse maps propagates the extrema. Both endpoint sequences increase since all preimages of any t ≥ M are larger than t.

For M = 10 and D = 7 the formulas give the following exact values.

| Height | First input | Last input |
| ---: | ---: | ---: |
| 0 | 7 | 7 |
| 1 | 14 | 21 |
| 2 | 28 | 210 |
| 3 | 77 | 21,210 |
| 4 | 588 | 1,002,002,120 |
| 5 | 39,879 | 2,120,211,102,222,111,122 |
| 6 | 289,789,899 | 112,010,101,201,200,111,212,011,111,010,122,100,222 |

These are endpoints only. The levels have gaps, and h need not be monotone.

## 3. A separation estimate

For the decimal map, suppose x ≥ 1000y with y positive. Choose k with 3^k ≤ y < 3^(k+1). Every preimage of y has at most k + 1 digits. On the other hand, for n < 10^(k+4),

    f(n) ≤ 9(3^(k+4) − 1)/2 < 365 · 3^k < x.

Consequently L(x) ≥ 10^(k+4) > 1000 U(y). A factor of 1000 between two targets therefore survives taking **any** two preimages.

Compare A_(h+3) with B_h. For h = 0, 1, 2 the ratios are 77/7, 588/21 and 39879/210. At h = 3 the ratio 289789899/21210 exceeds 1000. Applying the estimate inductively keeps it above 1000 for all h ≥ 3. Since A_h increases, the same lower bounds hold for larger height gaps. This proves both sharp factors and the digit-length result, as two numbers with the same digit length have ratio less than 10. □

**A consequence in the opposite direction.** Heights can drop by two as inputs increase, even arbitrarily far out. For example, 289,789,899 has height 6 and 1,002,002,120 has height 4. To see the infinite family, the recurrence gives A_8 = 3799998988878977887788877788787979. Thus B_6 > 1000 A_8. The same separation estimate, applied in reverse order of heights, implies B_h > 1000 A_(h+2) for every h ≥ 6. The increasing pair A_(h+2), B_h realizes a drop of two. A drop of three is impossible by the first result.

## 4. Independent checks and scope

Run `python3 mimic.py` with Python 3.9 or later and assertions enabled. The script compares both inverse formulas against complete four-digit searches for 105 pairs (M, b), covering 553,777 target cases. It separately iterates all 142,857 positive multiples of 7 through one million.

| Upper cutoff | Height 0 | 1 | 2 | 3 | 4 | 5 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10,000 | 1 | 2 | 15 | 441 | 969 | 0 |
| 1,000,000 | 1 | 2 | 15 | 656 | 87,307 | 54,876 |

The proof controls the range of possible heights. Determining their relative frequencies in long intervals remains a separate question.

## Sources and status

- [Open Problem Garden, M. Bhattacharyya, 2009](https://www.openproblemgarden.org/op/distribution_and_upper_bound_of_mimic_numbers) and [UnsolvedMath OPG-36961](https://www.unsolvedmath.com/problems/OPG-36961) give the question.
- [Bhattacharyya, Bandyopadhyay and Maulik, *Non-primes are recursively divisible* (2009), pp. 149–150](https://emis.de/ft/39404) give the definition and the decimal example.
- [Patterson, Fontana and Galindo, Pomona College, 2017, poster Pomona-4](https://www.pomona.edu/academics/departments/mathematics-statistics/departmental-news/posts/mathematics-student-poster-session-2017) report unboundedness and double-logarithmic growth.
- [Left to Solve, statement review](https://lefttosolve.com/p/opg-distribution-and-upper-bound-of-mimic-numbers) discusses earlier formal work on boundedness and finite level sets.

This AI-assisted note presents an elementary partial result. Priority has not been established, and the proof has not been peer reviewed.
