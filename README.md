# A284343 (i) in Lean 4

[The final theorem](A284343.lean) states that for every natural number
$n$ and every $c$ in $\{1,2,4\}$ there are nonnegative integers $x,y,z,w$
such that

$$
 y\leq z,\qquad n=x^2+y^2+z^2+w^2,\qquad
 c(2x+y-z)\in\{0\}\cup\{8^j:j\geq 0\}.
$$

The linear form is evaluated in the integers. The type of `OMA.solution`
spells out the statement from [Left to Solve](https://lefttosolve.com/p/oeis-a284343).
The formal statement is credited there to azmiozgen. The proof uses the
conjecture of Zhi-Wei Sun in [OEIS A284343](https://oeis.org/A284343) as
its target.

`PowerEight.proved` proves this assertion. `PowerEight.last_even` states
the ordered ternary conclusion on the previously unresolved inputs.
`PowerEight.cubes` gives part (i) of [OEIS A273432](https://oeis.org/A273432),
since the nonzero values above are cubes of powers of two. Neither part (ii)
is asserted.

## Replay

Use Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)
with a built Mathlib checkout at
`0df444a360eaa60ab8c11dca51a86af692955474`.
The corresponding formal-conjectures revision is
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
Mathlib is the sole external Lean import. The original conjecture file
is unnecessary for replay. All finite certificates are in the Lean source.

From the pinned Mathlib project, use Python 3 with its standard library.

```sh
lake env python3 /absolute/path/to/replay.py --check-sources
lake env python3 /absolute/path/to/replay.py
```

The first command checks the source hashes and import order. The second
also builds every module from source in a new temporary output directory,
prints its path, and checks the four axiom reports in `A284343.log`.
Allow several hours for this large computation, especially with a single
worker. The default is one Lean process at a time. If memory permits,
append `--jobs 2` to the second command. Temporary objects and logs are
retained for inspection. Each Lean process uses one worker thread.

[SHA256SUMS](SHA256SUMS) lists the modules in a valid build order.
The Python script only schedules Lean, checks file integrity, and inspects
diagnostics. It supplies no part of a proof. In particular, finite tests
use kernel reduction, including `decide +kernel`. The expected axiom report
for the result is

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Where to read the proof

Start at [Award](Award.lean) for the assembly and [Residual](Residual.lean)
for the final division into cases. Intermediate modules include earlier
partial results with their original credits. Here are the main steps.

### 1. The last residue class

[Tall](Tall.lean) defines the representation problem and the change of
variables. For a positive shift $t=2x+y-z$ put $A=3x-t$ and $B=y+z$.
The equation and order constraints become

$$
6n-t^2=2A^2+3B^2+6w^2,\quad
3\mid A+t,\quad B\equiv t\pmod2,\quad 0\le 2A-t\le 3B.
$$

The starting shifts for coefficients $1,2,4$ are $1,4,2$ respectively.
A zero shift instead leads to $n=3u^2+2v^2+w^2$ with $0\le u\le v$.
The four coordinates can then be $u,v-u,v+u,w$.

[Def11](Def11.lean), [OddLink](OddLink.lean) and [AllOdd](AllOdd.lean)
combine the earlier descent, simultaneous rotations, and the odd sieve.
The theorem `only_even_left` reduces the full problem to a restricted
set of inputs $n\ge 10^8$ congruent to $10$ modulo $16$.

[Residual](Residual.lean) normalizes a putative counterexample by writing
$6n-t^2=k^2D$, with $k=1$ or $2$. The norm $D$ is squarefree, is $2$
modulo $3$, and is $3$ or $6$ modulo $8$. All oriented frames of this
norm would be bad. A frame is a triple with squared norm $D$ whose first
two coordinates have the prescribed common nonzero residue modulo $3$,
and whose last coordinate is divisible by $3$. Bad frames lie in the
union of eight cones.

### 2. Prime tests and the finite sieve

For each of the 42 primes from $7$ through $197$, a square root of
$-D$ modulo the prime gives a usable isotropic line for every frame.
[Wheel](Wheel.lean) and [Scene](Scene.lean) track the resulting pair of
frames under the ternary rotation. The shift is a permutation. This
forces any nondecreasing integer rank to remain constant. [Eliminate](Eliminate.lean)
uses this observation to exclude transient paths and prove short-axis
obstructions. [Counting](Counting.lean) bounds the number of paths when
a prime is available. [PrimeSet](PrimeSet.lean) combines the prime tests.

For $D<250000000000000$, [Quarry](Quarry.lean) and [Surveys](Surveys.lean)
sieve the two possible classes $11$ and $14$ modulo $24$. [QuarryLink](QuarryLink.lean)
checks explicit witnesses for the surviving possibilities.
For larger $D$, every prime strictly between $3$ and $199$ must be inert.
That last case uses a count of frames in two directions.

### 3. Lower and upper counts

[Spin](Spin.lean), [Bands](Bands.lean), [Weights](Weights.lean) and
[Abundant](Abundant.lean) count quaternion lifts and bound the number
of lifts reaching a common endpoint. [Reserve](Reserve.lean) gives
a strict lower bound of $5\sqrt D/(16\log(4D))$ in the inert case.
For $D\equiv 6\pmod8$, [Third](Third.lean) improves it to
$15\sqrt D/(32\log(4D))$ using the position of the even coordinate.

For the upper count, encode each two-sided ternary walk by alternating
sector labels and digits. [Separation](Separation.lean) gives a lower
bound on squared distance for distinct walks agreeing on a word of $k$
digits. It is $C\cdot 3^{k+2}\cdot199$, except when a reflection
symmetry permits replacing $199$ by $3^{|s|}$, with $s$ the displacement
of the reflection center in half-steps. Here $C$ is $4$ for odd $D$ and
$2$ for even $D$.

[Reach](Reach.lean) checks how words extend, and bounds the number of
paths by the product of counts at the two ends. [Radius](Radius.lean)
checks the reflection test and bounds the diameter of a spherical
polygon using its rays. [Sprout](Sprout.lean) combines these results.
A terminal node chooses enough additional digits for separation to
exceed the diameter. Farther extensions add equally many digits at
both ends, preserving the reflection center. A recurrence with growth
factor $5/3$ controls the resulting path count at every scale.

[Crown](Crown.lean) sums over the four sector representatives with
multiplicities $1,1,2,4$. Put $E=D$ for odd $D$ and $E=2D$ for even
$D$. The tree certificates joined in [Subtotal](Subtotal.lean) give
the following upper bound for the number of frames.

$$
\frac{34331717}{256}\cdot
\frac{35\sqrt E}{15800000\log(4E)}.
$$

The coefficient $240322019/808960000$ is strictly less than $5/16$.
For odd $D$ this immediately contradicts the lower bound. For even $D$,
use $\sqrt{2D}\leq 3\sqrt D/2$ and $\log(8D)\geq\log(4D)$ to get
a contradiction with the stronger lower bound. Lean checks these
comparisons and the numerical constants.
