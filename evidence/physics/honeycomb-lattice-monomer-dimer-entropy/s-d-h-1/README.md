# Honeycomb monomer–dimer entropy from eight moments

At unit activity, the quantity bounded here is the natural logarithm of the number of matchings per vertex in the thermodynamic limit of the honeycomb lattice. Both endpoints of the proposed enclosure lie strictly inside those of [#285469](https://github.com/lefttosolve2/open-math-agents/pull/285469). The interval has width $4.5773226 \times 10^{-120}$, about 77 times narrower than that earlier claim. The exact entropy remains unknown.

## What changes

One more row makes the moment of order seven available. This permits a cubic Rayleigh trial from below and a separate quadratic trial weighted by **both** endpoints of a spectral interval from above. A sum-of-squares bound removes the strip dimension from the error in a power trace. Reconstruction in tiles frees the modular data progressively as the integer output is built.

I modified [Ajaypal260's Apache-2.0 program at 670b381](https://github.com/lefttosolve2/open-math-agents/pull/285469), retaining the reflected-strip method, exact modular contraction, transverse trace filters and logarithm routines. The prior work includes [TheBeems #267863](https://github.com/lefttosolve2/open-math-agents/pull/267863), [MoistGavin #267256](https://github.com/lefttosolve2/open-math-agents/pull/267256), [Moussan #261607](https://github.com/lefttosolve2/open-math-agents/pull/261607), [NickPlaysCrypto #251469](https://github.com/lefttosolve2/open-math-agents/pull/251469) and the rank-196 witness of [Igor Kotenkov #222235](https://github.com/lefttosolve2/open-math-agents/pull/222235). The source header records the changes. The previous interval is only a benchmark. No bound from a pending submission is assumed.

## Counting on the cylinder

Use a periodic row of $2m=832$ vertices. Given the vertical bit $i$, compatibility of the horizontal bits at one vertex is encoded by

$$
T_0=\begin{pmatrix}1&1\\1&0\end{pmatrix},\quad
T_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$

For vertical masks $a,b$ of $m$ bits let $R_{ab}=\mathrm{tr}\prod_j T_{a_j}T_{b_j}$. This trace counts precisely the allowed horizontal edges with the given incident vertical edges. The alternating vertical arrangement makes the count on an even height $2h$ with free ends the empty-mask entry of $(RR^T)^h$ on the diagonal. The matrix $R$ is positive since all horizontal edges may be absent. By cyclicity of trace it commutes with cyclic shift, and $R^T$ equals $R$ times a shift. Thus $R$ is normal and acts symmetrically on shift-invariant vectors. Its positive Perron vector is shift invariant by uniqueness. If its eigenvalue is $\lambda$, the cylinder entropy is $\log(\lambda)/(2m)$.

To pass to the plane use [Abért, Csikvári and Hubai, Section 2](https://arxiv.org/abs/1405.6740). On a finite graph the absolute matching polynomial at $i=\sqrt{-1}$ equals the count of matchings. The log per vertex consequently averages $\frac12\log(1+x^2)$ over the uniform measure on its roots with multiplicity. This measure is the vertex average of the spectral measures at the roots of the trees of simple paths. At maximum degree three, $x^2\le 8$. Moment $2j$ counts returning walks in the tree, reaching depth at most $j$. At $j<2m$ the cylinder and plane path trees agree to that depth, since a path wrapping to a different lift of a visited vertex needs at least $2m$ steps. The proportion of sites near any free boundary tends to zero at fixed depth.

Write $x^2=4+4\cos\theta$. The integrand equals $\log 2+\Re\log(1+e^{i\theta}/2)$. Cosine terms of degrees below $2m$ are polynomials in $x^2$ whose averages agree in the two limits. The total discrepancy from both remaining tails is at most $2\sum_{j\ge 2m}1/(j2^j)\le 2/((2m)2^{2m-1})$.

## The eight moments

The witness specifies signed integer matrices $A_0,A_1$ of order $d=196$ and scale $s=10^{65}$. Let $f(a)=\mathrm{tr}\prod_i(A_{a_i}/s)$. This vector is shift invariant. For $0\le k\le7$ contract the same row orientation $k$ times between two copies of $f$. In a column of two vertices per row, let $x,y$ denote the $k$ horizontal bits entering and leaving it. At the top and bottom use vertical bits $a,b$. The program constructs

$$
W_{a x b y}=\sum_{a_0=a,\,a_k=b}\prod_{j=1}^k (T_{a_{j-1}}T_{a_j})_{x_j y_j},
\qquad
(Hv)_x=\sum_{a,b,y} W_{a x b y} A_a v_y A_b^T.
$$

Only intermediate bits are summed in the first expression. At order zero use $\delta_{ab}$. Expanding the trace over the horizontal mask and the two boundary indices closes the cylinder, giving $M_k=f^TR^kf=\mathrm{tr}((H/s^2)^m)$. The largest dimension is $2^7 d^2=4,917,248$.

Let $P$ be the supplied diagonal sign matrix. Exact tests check $A_a^T=P A_a P$ and $W_{a x b y}=W_{b,\mathrm{rev}(y),a,\mathrm{rev}(x)}$, where rev reverses the bit order. Transpose the boundary blocks and reverse the horizontal order to get the orthogonal involution $(Jv)_x=P v_{\mathrm{rev}(x)}^T P$. The identities imply $H^T=JHJ$.

## Dimension-free trace error

The trial $v$ has integer entries and first coordinate $U=10^{78}$. Set $h=\lfloor(Hv)_0/U\rfloor$, $B=H/h$, $x=v/\|v\|_2$, $w=Jx$, and $\epsilon=10^{-65}$. An exact recomputation checks

$$
h>0,\quad\|Bx-x\|_2<\epsilon,\quad w^Tx>0.9,\quad\|B\|_F^2<1.249.
$$

The first norm uses the maximum residual entry times the square root of the dimension and $\|v\|\ge U$. For the second norm form $G_{ij}=\langle A_i,A_j\rangle_F$ and flatten $W$ as $Q_{(a,b),(x,y)}$. Expanding the squared entries gives $\|H\|_F^2=\langle G\otimes G,QQ^T\rangle_F$.

In an orthonormal basis starting with $x$, write $B=\left(\begin{smallmatrix}t_0&b_0^T\\ c_0&D\end{smallmatrix}\right)$. Then $|t_0-1|,\|c_0\|<\epsilon$ and $\|b_0\|,\|D\|<1/2$ since $1.249-(1-\epsilon)^2<1/4$. On $|u-1|\le4\epsilon$, the geometric series gives $\|(uI-D)^{-1}\|<4$. Thus $t_0+b_0^T(uI-D)^{-1}c_0$ maps this real interval continuously into itself. A fixed point $\alpha$ is an eigenvalue with eigenvector $x+e$, where $e\perp x$ and $\|e\|<4\epsilon$.

Reflection gives $\|B^Tw-w\|<\epsilon$. For $\rho=w^TBx/(w^Tx)$ we have $|1-\rho|<\epsilon/0.9$. Hence

$$
|\alpha-\rho|=\left|\frac{w^T(B-\rho I)e}{w^T(x+e)}\right|
< \frac{(1+1/0.9)\epsilon\cdot4\epsilon}{0.9-4\epsilon}<16\epsilon^2.
$$

Schur triangularization bounds the sum of the squared moduli of the other eigenvalues by $1.249-(1-4\epsilon)^2<1/4$. Therefore, for $m\ge2$, their absolute $m$th powers sum to at most $(1/2)^{m-2}/4=2^{-m}$. This is why the code can use the single error $(h/(2s^2))^m$ around the $m$th power of the leading interval $h(\rho\pm16\epsilon^2)/s^2$, even for the largest strip.

## Exact product checks

Floating-point iterations and defect corrections propose the integer $v$. Only a fresh computation of $Hv$ with integer matrix products enters the proof. For each trial-division prime $p<2^{27}$, form $A_a v_y$ modulo $p$, mix with $W$ over $a,y$, then right multiply by $A_b^T$ and sum over $b$, reducing modulo $p$ between stages. Even the double product uses fewer than $2^{63}$ in magnitude since $2d\,2^{54}<2^{63}$. The checked mixing row sums are below $2^{30}$. Entries of $W$ are bounded by $4^7$ by induction in the two-term extension, so its Gram matrix also fits. The boundary Gram and remaining scalar products use Python integers.

Let $S$ be the largest absolute row sum of either boundary matrix. With $|v_i|\le4U$, each output has magnitude at most $L=4US^2\max_x\sum_{a,b,y}W_{a x b y}$. Choose the prime product $P_*>4L$. For output $z$ let $c_i$ be its residue multiplied by the inverse of $P_*/p_i$ modulo $p_i$ and reduced to $[0,p_i)$. Then $\sum_i c_i/p_i$ differs from $z/P_*$ by an integer. Recover that integer by nearest rounding, since $|z/P_*|<1/4$ and flooring the terms at 32 binary fractional bits introduces error below $128/2^{32}$. Subtract that integer times $P_*$ from $\sum_i c_i(P_*/p_i)$.

Conversion uses base $2^{16}$ with signed top limb on input. At most 128 primes and 128 limbs are allowed. Input and reconstruction dot products use terms bounded by $2^{43}$ and at most 129 terms. Signed carry propagation fits in 64 bits. The residue-times-inverse products are below $2^{54}$ and the shifted numerators below $2^{59}$. Output has at least 32 guard bits above $P_*$. The reconstruction drops each tile after loading the last residues it needs.

## Spectral support

On the shift-invariant subspace the Rayleigh quotient at $Rf$ is $M_3/M_2$. Thus $t=M_{3,\rm lo}/M_{2,\rm hi}>0$ gives $\Lambda=\lambda/t\ge1$. The code certifies that the other real eigenvalues of $R/t$ are all in $[a,b]=[-0.007996,0.13391]$ using the two filters of #267863.

For $1\le p+q\le14$ normality identifies the mixed sums of $z^p\bar z^q$ over the full spectrum with $\mathrm{tr}(R^p(R^T)^q)/t^{p+q}$. The sum is real and symmetric in $p,q$. For the numerator contract the torus in the other direction. A column matrix $C$ on $p+q$ horizontal bits has entries obtained by taking the vertical trace of local matrices with vertical indices $i,j$. The local entries are $(T_iT_j)_{xy}$ in the first $p$ rows and $(T_iT_j)_{yx}$ in the last $q$. The routine **step** tracks both possible initial bits and closes the vertical trace. Closing $m$ columns gives $\mathrm{tr}(C^m)$.

All entries of $C$ are positive by choosing every vertical bit zero. For a checked positive vector $v$, the inequalities $lv\le Cv\le uv$ give $l\le\rho(C)\le u$. Summing the tensor squares of the four local matrices gives the same matrix in either orientation. The trace of its $(p+q)$th power is $\|C\|_F^2$ by expansion. The check $\|C\|_F^2\le5l^2/4$ bounds all nonleading moduli by $l/2$ as before. With $\eta=(2^{p+q}-1)2^{-416}$ this justifies $[l^m(1-\eta),u^m(1+\eta)]$.

The two symmetric real-coefficient filters $P(z,\bar z)$ are real valued. On the real line, the coefficients of the translated polynomial expanding away from 1 or the tested endpoint $c$ all have the same strict sign. Thus $|P|$ cannot decrease along the tested rays. Summing the squares over the whole spectrum with signed mixed-trace bounds gives a strict upper bound below $P(1,1)^2+P(c,c)^2$. The Perron term already accounts for at least the first square, excluding any other real eigenvalue on the outer ray.

## Degree-seven bounds on the Perron value

Let $\mu$ be the spectral measure of $R/t$ at $f$ on the shift-invariant subspace, multiplied by $t^2/M_{2,\rm hi}$. Its moments through degree seven are $M_jt^{2-j}/M_{2,\rm hi}$ and its support is contained in $[a,b]\cup\{\Lambda\}$. For a weight $w$ and a polynomial $Q$, put

$$
D=\int w(x)Q(x)^2\,d\mu,\qquad N=\int xw(x)Q(x)^2\,d\mu .
$$

* For the lower bound take $w=1$ and $Q$ cubic. The integrand of $N-\Lambda D$ is everywhere nonpositive.
* For the upper bound take $w=(x-a)(x-b)$ and $Q$ quadratic. On $[a,b]$ both $x-\Lambda$ and the weight are nonpositive. At $\Lambda$ the product vanishes. Thus $N-\Lambda D\ge0$.

Both numerators have degree at most seven. The code clears the weight denominators by a positive factor. It explicitly checks that each denominator has a positive lower endpoint, a necessary step for the signed upper test.

To obtain trials, set $Q=1+(x-1)P$ and take the stationary equations for $\int(x-1)wQ^2$ on midpoint data. With $h_i=\int x^i(x-1)^2w$ these equations are $\sum_j(h_{i+j+1}-h_{i+j})P_j=-h_i$. Cramer's rule supplies integer coefficients after scaling the entire polynomial by the determinant. No claim of optimality enters the proof. Expand $w Q^2$ and use the sign of every coefficient to bound the integrals with moments rounded outward at $10^{-174}$. For the lower quotient take a positive lower numerator and upper denominator. For the upper one take the upper numerator and lower denominator.

Multiply by $t$, take the natural log and divide by $2m$. The log routine removes an integer power of two and uses $2\operatorname{atanh}((y-1)/(y+1))$ for $1\le y\le2$. With 180 terms, the positive omitted tail is at most $2\cdot 3^{-361}/(361(1-1/9))<10^{-158}$. All operations in the series round outwards. Finally include the cylinder error on both sides and round out at 133 decimal places. The claim allows outward rounding to 127 places.

## Column factorization and checks

For each fixed pair of boundary matrix indices, the exact mix is performed one horizontal bit at a time. In the order (vertical, horizontal), take inputs $(a,b,c,d)$ for bit pairs $00,01,10,11$. Direct expansion of $T_iT_j$ gives the update $(2a+b+c+d,a+b,a+c,a)$, now indexed by the next vertical bit and the incoming horizontal bit. Iterating along the column sums over every intermediate vertical bit once. All intermediates are nonnegative, and even $5^7 2^{27}$ is below the signed 64-bit limit. Tiles over the boundary indices are independent. The dense floating-point mix remains only in the untrusted proposal step.
