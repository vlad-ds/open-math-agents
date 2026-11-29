# The Schur-function identity for quantum time delay

Marcel Novaes reduced the agreement of two formulas for time-delay statistics to a sum over partitions. His paper proves the sum for hooks. Here we prove **equation (30) for every partition**, as a formal series at infinity. There is a normalization error in the inverse-Schur rewrite in equation (31) and in the MathOverflow question. We give a counterexample to the posted formula at the end.

[Original question](https://mathoverflow.net/questions/414165/identity-involving-schur-polynomials-binomial-coefficients-and-contents-of-part) · [Novaes, equations (19), (21), and (30)–(35)](https://arxiv.org/pdf/2209.05963) · [Published paper](https://doi.org/10.1016/j.physd.2022.133611)

Novaes's [April 2026 survey, section 4.2](https://arxiv.org/pdf/2604.13193#page=7) identifies the outstanding identity in the ideal-contact time-delay model. A [second proof using determinants](giambelli.md) shows exactly why the hook cases imply every case. The two proofs work by different methods.

## Physical consequence

The Wigner–Smith time-delay matrix $Q$ describes the delays of waves scattered by an open chaotic cavity. In the ideal-contact model with broken time-reversal symmetry, equation (27) of Novaes's paper computes a family of delay statistics by adding contributions from classical paths. Equation (28) gives the random-matrix prediction for the same statistics. The theorem below identifies these formulas coefficient by coefficient in the inverse number of channels, for every partition. For example, $(2,2)$ is the first shape outside the hook family. With $M\ge4$ channels and classical dwell time $\tau_D$, the resulting identity reads

$$
\mathbb E\!\left[(\operatorname{Tr} Q)^4
+3(\operatorname{Tr} Q^2)^2
-4(\operatorname{Tr} Q)(\operatorname{Tr} Q^3)\right]=(M\tau_D)^4 .
$$

Indeed the expression inside brackets is $12s_{(2,2)}(Q)$; the diagram is its own transpose and its hook product is $12$. The random-matrix prediction itself was already known. The step proved here is its agreement with the semiclassical sum for arbitrary shapes. [Araujo's October 2026 work](https://arxiv.org/pdf/2610.04170#page=3) takes the ideal-contact random-matrix prediction as input and studies the effect of a tunnel barrier.

## Statement

For a partition $\nu$, write $H_\nu$ for its product of hook lengths, $D_\nu$ for its number of diagonal boxes, and $t_\nu$ for the product of its nonzero contents. A box in row $i$ and column $j$ has content $j-i$. Put

$$
P_\nu(z)=\prod_{(i,j)\in\nu}(z+j-i).
$$

Let $C_{\lambda\rho}$ be the stable Schur coefficients of $s_\lambda(x_1/(1-x_1),x_2/(1-x_2),\ldots)$, expanded in homogeneous degrees. As in equation (19) of the paper, only diagrams $\rho\supseteq\lambda$ occur. With $\lambda'$ denoting the transpose, the identity is

$$
\sum_{\rho\supseteq\lambda,\ D_\rho=D_\lambda}
 C_{\lambda\rho}\frac{t_\rho^2}{H_\rho P_\rho(M)}
 =\frac{t_\lambda^2}{H_\lambda P_{\lambda'}(M)}.
$$

For the coefficient of $M^{-d}$ only $|\rho|\le d$ can contribute. No evaluation of an infinite sum at an integer pole is required.

## A finite-dimensional identity

Fix a positive integer $n\ge\ell(\lambda)$. On the unit cube use the probability density proportional to

$$
\Delta(x)^2\prod_{i=1}^n(1-x_i)^M,\qquad
\Delta(x)=\prod_{i<j}(x_j-x_i),
$$

with $M$ real and sufficiently large. Write $y_i=x_i/(1-x_i)$. We need the following two exact normalized moments:

$$
\mathbb E[s_\rho(x)]=\frac{P_\rho(n)^2}{H_\rho P_\rho(M+2n)},\qquad
\mathbb E[s_\lambda(y)]=\frac{P_\lambda(n)^2}{H_\lambda P_{\lambda'}(M)}. \tag{1}
$$

The first is the Schur integral in Novaes's equation (21) divided by its value for the empty partition. We derive both to make the shift and transpose explicit. For $\ell(\nu)\le n$ set $a_i=\nu_i+n-i$ and $a_i^0=n-i$. The Schur alternant and the determinant integration identity (expand the two determinants and integrate) give the normalized moment as a ratio of determinants with rows indexed by $a_i$ versus $a_i^0$ and columns $j=0,\ldots,n-1$. The scalar moments for the first determinant are

$$
\int_0^1 x^{a+j}(1-x)^M dx
=\frac{\Gamma(M+1)\Gamma(a+j+1)}{\Gamma(M+a+j+2)}.
$$

Pull $\Gamma(M+1)\Gamma(a+1)/\Gamma(M+a+n+1)$ from each row. The remaining entries are polynomials in $a$ of degree at most $n-1$:
$(a+1)_j(M+a+j+2)_{n-1-j}$, with rising factorials. Their determinant is a constant times the Vandermonde in the $a_i$, by writing the columns in the monomial basis. The constant is nonzero since the empty-partition integral is positive. In the ratio the Vandermondes give $s_\nu(1^n)=P_\nu(n)/H_\nu$. The ratio of row factors is $P_\nu(n)/P_\nu(M+2n)$. This proves the first formula. A partition of length greater than $n$ contributes zero on both sides because $P_\rho(n)=0$.

For the second determinant change variables to $y$. The density becomes proportional to $\Delta(y)^2\prod(1+y_i)^{-M-2n}$ on the positive orthant. The scalar moments are now

$$
\int_0^\infty y^{a+j}(1+y)^{-M-2n}dy
=\frac{\Gamma(a+j+1)\Gamma(M+2n-a-j-1)}{\Gamma(M+2n)}.
$$

Pull $\Gamma(a+1)\Gamma(M+n-a)/\Gamma(M+2n)$ from each row. The remaining polynomials are $(a+1)_j(M+n-a)_{n-1-j}$. The same determinant argument gives the same Vandermonde ratio. The row factors now have ratio $P_\nu(n)/P_{\nu'}(M)$ because
$\Gamma(M+i-\nu_i)/\Gamma(M+i)=\prod_{j=1}^{\nu_i}(M+i-j)^{-1}$. This proves (1).

## Why one may expand before integration

Fix a truncation degree $d$. Subtract from $s_\lambda(y)$ its Schur expansion in $x$ through total degree $d$. Multiply the remainder by $\prod_i(1-x_i)^{|\lambda|}$. The result is a polynomial with no monomial below degree $d+1$, so its absolute value on the cube is bounded by a constant times $(\sum_i x_i)^{d+1}$. In the remaining integral the weight has exponent $M-|\lambda|$. Put $x_i=u_i/M$. For $M\ge 2|\lambda|+1$ the weight is bounded by $\exp(-\sum_i u_i/2)$, whose product with any polynomial is integrable. The unnormalized remainder integral is therefore $O(M^{-n^2-d-1})$. The normalizing integral is asymptotic to a positive constant times $M^{-n^2}$ by the same substitution and dominated convergence. Thus the normalized error is $O(M^{-d-1})$. All constants here can depend on fixed $n,d,\lambda$.

Combining the two evaluations in (1) now gives a coefficientwise identity at $M=\infty$:

$$
\sum_{\rho\supseteq\lambda} C_{\lambda\rho}
\frac{P_\rho(n)^2}{H_\rho P_\rho(M+2n)}
=\frac{P_\lambda(n)^2}{H_\lambda P_{\lambda'}(M)}. \tag{2}
$$

## Extracting the identity at zero dimension

For each coefficient of $M^{-d}$, the sum in (2) is finite and both sides are polynomials in $n$ with rational coefficients. They agree at every integer $n\ge\max(1,\ell(\lambda))$. They therefore agree as polynomials. Extract the coefficient of $n^{2D_\lambda}$ on both sides. Every $\rho$ in the sum contains $\lambda$, so $D_\rho\ge D_\lambda$. The first term of $P_\rho(n)$ is $t_\rho n^{D_\rho}$. Thus terms with more diagonal boxes vanish, and for equal diagonal counts only the constant term in $n$ of $1/P_\rho(M+2n)$ is used. This is exactly the stated identity for every partition.

## Why the formula on MathOverflow fails

By the hook-content formula, $s_\rho(1^M)=P_\rho(M)/H_\rho$. Hence $1/(H_\rho P_\rho(M))=1/(H_\rho^2s_\rho(1^M))$. Dropping $H_\rho^2$ changes the assertion. For example take $\lambda=(1)$. In degrees one to three the Schur expansion of $\sum_{j\ge1}p_j(x)$ is $s_1+(s_2-s_{11})+(s_3-s_{21}+s_{111})$. In the first posted sum the two size-two terms contribute $-4$ to the coefficient of $M^{-3}$ and the three size-three terms contribute $24-3+24=45$. Sizes above three contribute zero. The resulting coefficient is $41$, while the posted right side $1/M$ has coefficient zero. The edited formula on the same page gives $-2+(8-1+8)=13$ at the same order. These discrepancies concern the two posted formulas. Equation (30), proved above, keeps the hook factors throughout.

This is a written proof. It has not been formalized in Lean.
