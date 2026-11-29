# A second proof: all partitions follow from the hook case

This proves the all-partitions time-delay identity in [Novaes's equation (30)](https://arxiv.org/pdf/2209.05963#page=6) directly from his hook case. It uses formal power series and finite determinants. The [first proof](README.md) evaluates an integral and does not use the hook case.

## Two determinants

Write a partition $\lambda$ in Frobenius coordinates $(a_1,\ldots,a_d\mid b_1,\ldots,b_d)$. At its $i$th diagonal box there are $a_i$ boxes to the right and $b_i$ below. Both sequences are strictly decreasing nonnegative integers. Write $(a\mid b)$ for a single hook. Put

$$
w_\lambda=\frac{t_\lambda^2}{H_\lambda P_\lambda(M)},\qquad W_{ab}=w_{(a\mid b)} .
$$

The two determinantal identities we need are

$$
s_\lambda(x)=\det[s_{(a_i\mid b_j)}(x)]_{i,j=1}^d,
\qquad
w_\lambda=\det[W_{a_i b_j}]_{i,j=1}^d. \tag{1}
$$

The first is Giambelli's formula. For the second, the Frobenius form of the hook-length formula gives

$$
H_\lambda^{-1}
=\frac{\det[(a_i+b_j+1)^{-1}]}{\prod_i a_i!b_i!}.
$$

The diagonal hooks partition the diagram, so $t_\lambda^2=\prod_i(a_i!b_i!)^2$ and
$P_\lambda(M)=\prod_i M\prod_{r=1}^{a_i}(M+r)\prod_{s=1}^{b_i}(M-s)$.
Multiplying rows and columns of the last determinant by the corresponding factors proves (1). Explicitly,

$$
W_{ab}=\frac{a!b!}{(a+b+1)M\prod_{r=1}^a(M+r)\prod_{s=1}^b(M-s)} .
$$

## The substitution factors on hooks

Let $\phi(x)_i=x_i/(1-x_i)$ and let $H_x(u)=\prod_i(1-ux_i)^{-1}$ and $E_x(v)=\prod_i(1+vx_i)$. The generating identity for hook Schur functions is

$$
\sum_{a,b\ge0}s_{(a\mid b)}(x)u^av^b
=\frac{H_x(u)E_x(v)-1}{u+v}.
$$

Under $x\mapsto\phi(x)$ the product $H_{\phi(x)}(u)E_{\phi(x)}(v)$ equals $H_x(1+u)E_x(v-1)$. The sum of the new arguments is still $u+v$. Comparing coefficients gives

$$
s_{(a\mid b)}(\phi(x))=\sum_{A,B\ge0} K_{aA}L_{bB}s_{(A\mid B)}(x),
\quad K_{aA}=\binom Aa,\quad L_{bB}=(-1)^{B-b}\binom Bb
$$

when $A\ge a, B\ge b$, with zero entries otherwise. All substitutions are well defined degree by degree in $x$.

Apply Giambelli to $s_\lambda(\phi(x))$ and expand by Cauchy–Binet, first on the arms and then on the legs. Choose both index sets in decreasing order. Giambelli changes the inner minor $\det[s_{(A_i\mid B_j)}(x)]$ back to the Schur function $s_{(A\mid B)}(x)$. Thus the substitution coefficients for rank $d$ are

$$
C_{\lambda,(A\mid B)}=\det[K_{a_i A_j}]\det[L_{b_i B_j}].
$$

Only partitions of the original diagonal rank occur. This calculation applies to finite truncations in total degree and hence to the full homogeneous expansion.

## Using the proved hook identity

Section 4.1, equation (35), of Novaes's paper proves exactly

$$
\sum_{A,B\ge0}K_{aA}W_{AB}L_{bB}=W_{ba}
$$

in the formal expansion at $M=\infty$. The proof in the paper credits [Max Alekseyev's scalar summation](https://mathoverflow.net/questions/414906). Equivalently this scalar identity follows by taking $\lambda=(a\mid b)$ in the separate integral argument.

Using the formula for $C$ and then the second identity in (1), the desired left side is

$$
\sum_{A,B}\det[K_{a_i A_j}]\det[W_{A_i B_j}]\det[L_{b_i B_j}]
=\det\left[\sum_{A,B\ge0}K_{a_i A}W_{AB}L_{b_j B}\right]_{i,j=1}^d
=\det[W_{b_j a_i}]=w_{\lambda'} .
$$

The sum on the left is over decreasing $d$-tuples, while the sum inside the determinant is over single arm and leg indices. For a coefficient through $M^{-k}$ all indices can be truncated at $k$, since $W_{AB}$ begins in degree $M^{-(A+B+1)}$. Thus the displayed Cauchy–Binet step is an identity of finite matrices at every order. Finally $w_{\lambda'}=t_\lambda^2/(H_\lambda P_{\lambda'}(M))$, precisely the right side of equation (30).

The case $d=0$ uses the empty determinant. This argument covers every rank.
