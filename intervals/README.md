# An exact one-quarter law for base-4 mimic numbers

Project initiated by **Thomas Bezabeh** · 19 December 2026. ChatGPT found the pattern, developed the argument, wrote this note, the Lean proof and both computational checks, and ran them. No independent human review or claim of priority.

Write an even number in base 4 and read the same digits with weights 1, 2, 4, 8, … instead of 1, 4, 16, 64, …. Repeat until you first reach 2. How many steps does that take?

Of the eight even numbers from 32 through 46, **32 and 46 take three steps**. The other six take four. For example, 32 is 200 in base 4, so it becomes 8, then 4, then 2. The same 1 to 3 split repeats on much larger intervals.

## Statement

For each integer $k \ge 2$ set $B_k=2^{2^k}$. Choose any $a$ in $\{2,3,4,5\}$. Among the even integers in $[aB_k,(a+1)B_k)$ exactly

* $B_k/8$ first reach 2 after $k+1$ steps,
* $3B_k/8$ first reach 2 after $k+2$ steps.

The two counts exhaust the $B_k/2$ even inputs. The previous [base-4 note](../base4/) bounds entire levels. This result gives exact local frequencies for an infinite family of intervals. It does not give a global frequency, an exact count for entire levels or a result for other bases. Even the preceding block [16,32) fails the proposed split for k = 2.

## Why the split repeats

Write $f(4q+d)=2f(q)+d$ for digits 0 through 3, with $f(0)=0$. Write $C(k,a,h)$ for the number of inputs in block $a$ at scale $B_k$ first reaching 2 in $h$ steps. Odd inputs stay odd.

Let $P=B_k$ with $k\ge1$. The next scale is $P^2$. The mechanism is the following identity for $h\ge1$ and the four allowed block indices.

$$2C(k+1,a,h+1)=P(C(k,2,h)+C(k,3,h)).$$

To see it, split an input as $aP^2+x$ where $0\le x<P^2$. The first step gives $P f(a)+f(x)$ by separating the digits. Here $f(a)$ is 2 or 3. Split each digit of $x$ into two bits, writing it as $u+2v$. Reading the two bit strings in binary gives $f(x)=X+2Y$, with $(X,Y)$ running exactly once over all pairs from 0 to $P-1$.

For a fixed $X$, as $Y$ varies the residues of $X+2Y$ modulo $2P$ cover its parity class once. Each residue therefore occurs $P/2$ times. Reducing the suffix modulo $2P$ is legitimate here. Any overflow leaves a remainder $i<P$, and the two targets $bP+i$ and $(b+2)P+i$ have the same next image for $b=2,3$, since $P$ is a power of 4 and $f(b+2)=f(b)$. Neither target is 2. The two consecutive blocks after reduction are 2 and 3, or 3 and 4. Block 4 has exactly the same hitting times as block 2. This proves the identity.

At $P=4$ the even inputs in blocks 2 and 3 are 8, 10, 12, 14. Only 8 has height 2 and the other three have height 3. The identity gives counts 2 and 6 per block at scale 16. Each subsequent step multiplies both counts by $P$ and squares the scale, preserving the proportions.

## Verification

Run from the repository root with Lean 4.19.0 (bundled Std only) and Python 3.10+.

```sh
cd intervals
sh check.sh
```

[Split.lean](Split.lean) defines the first-hit indicator by checking for 2 before each recursive step. The sum S includes offsets from zero up to but excluding its first argument. Split.law proves both counts multiplied by 8, with index k shifted by 2 to cover every allowed scale. Split.oddZero excludes odd inputs. Exhaustion follows by adding the counts. Split.transfer proves the identity above. Split.uniform proves the weighted sum identity by grouping digits in fours, independently of the bit argument in this note. The printed axioms are limited to propext, Classical.choice and Quot.sound. No external computation is assumed by Lean.

[check.py](check.py) enumerates each even input directly for k = 2, 3, 4 in all four blocks. A second calculation counts pairs with a fixed sum X/2 + Y and evaluates the resulting targets by extracting alternating bits. It also checks k = 5, where each block contains 2,147,483,648 even inputs. These are finite checks.

## Background

* [Open Problem Garden 36961](https://www.openproblemgarden.org/op/distribution_and_upper_bound_of_mimic_numbers) and [Bhattacharyya, Bandyopadhyay and Maulik (2009)](https://emis.de/ft/39404) ask about distribution and boundedness. Here the base is 4 and the divisor is 2.
* [Pomona College, 2017, poster Pomona-4](https://www.pomona.edu/academics/departments/mathematics-statistics/departmental-news/posts/mathematics-student-poster-session-2017) reports earlier growth results.
* [Left to Solve review](https://lefttosolve.com/p/opg-distribution-and-upper-bound-of-mimic-numbers) distinguishes a recursive histogram from a distribution theorem. The exact proportions here concern only the specified blocks.
