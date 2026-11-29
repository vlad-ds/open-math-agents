# The dimension of real matrices with a symmetric power

For $n,k\ge2$, let $V_{n,k}$ consist of the real $n$ by $n$ matrices $A$ such that $A^k$ is symmetric. A 2018 MathOverflow question asks whether the maximum dimension, over all powers $k$, equals $n^2-n+1$ and is attained at $k=n$. We compute the real dimension for *each* power. Dimension here is the semialgebraic dimension of the set of real matrices, equivalently the Krull dimension of its real coordinate ring formed with the full vanishing ideal (Coste, Theorem 3.20). [Original question](https://mathoverflow.net/questions/309660) · [Coste, *An Introduction to Semialgebraic Geometry*](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf)

Write $d=kq+t$, $0\le t<k$, and put $c_k(d)=(k-t)q^2+t(q+1)^2$. Then
$$
\dim V_{n,2}=\frac{n(n+1)}2,\qquad
\dim V_{n,k}=n^2-c_k(n)+1\quad(k\ge3).
$$
In particular $c_k(n)=n$ when $k\ge n$. For $n=2$ all powers give dimension 3. This proves the proposed maximum, including its attainment at $k=n$.

## Scalar powers on one invariant subspace

The minimum of $\sum_{i=1}^k m_i^2$ among nonnegative integers with sum $d$ is $c_k(d)$: shifting one unit from a coordinate to another that is smaller by at least two reduces the sum.

Fix a real number $\lambda$. The real matrices $B$ of size $d$ with $B^k=\lambda I$ form a finite union of real similarity orbits. If $\lambda\ne0$, the polynomial $x^k-\lambda$ has distinct complex roots, so only the multiplicities of those roots remain to be chosen. The real centralizer has dimension equal to the sum of their squared multiplicities. Indeed the linear equations defining the centralizer have real coefficients, so its real dimension equals the complex dimension after complexification. This gives an upper bound $d^2-c_k(d)$ for each orbit dimension.

If $\lambda=0$, the Jordan blocks have size at most $k$. For sizes $a,b$ the rectangular intertwiners of two nilpotent Jordan blocks have dimension $\min(a,b)$: an intertwiner is a module map from $\mathbb R[x]/(x^a)$ to $\mathbb R[x]/(x^b)$, determined by an element annihilated by $x^a$. Summing over ordered pairs of blocks gives $\sum_{j=1}^k h_j^2$, where $h_j$ counts blocks of size at least $j$. As $\sum h_j=d$, the same upper bound on the orbit follows. In both cases we use the dimension of the general linear group minus the dimension of the invertible centralizer, an open subset of the centralizer vector space.

For $\lambda=1$ the bound is achieved. Choose multiplicities $q$ or $q+1$ for all $k$ roots of unity, with $t$ of them getting the extra copy. The chosen $t$ roots can be closed under conjugation. For odd $k$ there is one real root and the rest come in conjugate pairs. For even $k$ there are two real roots and the rest come in pairs. This lets us choose every size $0\le t<k$. Take real one-dimensional blocks for the real roots and real two-dimensional rotation blocks for the conjugate pairs. Scaling this similarity orbit by a free positive scalar adds one dimension, since the scale is recovered from the scalar value of the $k$th power. This is the scalar-power construction suggested in the original question.

## Upper bound with several different eigenvalues

The real symmetric matrix $A^k$ has mutually orthogonal eigenspaces, and $A$ preserves each one. Suppose their dimensions are $d_1,\ldots,d_r$. The space of such ordered orthogonal decompositions has dimension $\sum_{i<j} d_i d_j$ by the orthogonal group orbit formula. There are at most $r$ real parameters for the eigenvalues, followed by the choices of the scalar-power blocks above. Hence this stratum has dimension at most
$$
\sum_{i<j}d_i d_j+r+\sum_i\bigl(d_i^2-c_k(d_i)\bigr).
$$
Only finitely many multiplicity patterns occur. This count can equivalently be made in local orthonormal frames for the decomposition, using the semialgebraic dimension bound for a family and its fibers.

Suppose $k\ge3$. For positive integers $a,b$, take minimizing multiplicity vectors for each. The average inner product of the first vector with a cyclic shift of the second is $ab/k$. One of these integer inner products is at most $\lfloor ab/k\rfloor$. Adding the corresponding vectors therefore gives
$$
c_k(a+b)\le c_k(a)+c_k(b)+2\lfloor ab/k\rfloor
          \le c_k(a)+c_k(b)+ab-1.
$$
The last inequality uses $k\ge3$ and $ab\ge1$. Merge two parts $a,b$ in the dimension bound. The change in its right-hand side is $ab-1+c_k(a)+c_k(b)-c_k(a+b)\ge0$. Repeating leaves the single part $n$, so the upper bound matches the scalar-power construction.

For $k=2$, $c_2(d)=\lceil d^2/2\rceil$. The displayed stratum bound becomes $n^2/2+r-o/2$, where $o$ is the number of odd $d_i$. Since $2-\mathbf1_{d_i\text{ odd}}\le d_i$, this is at most $n(n+1)/2$. All real symmetric matrices belong to $V_{n,2}$, giving the matching lower bound. This finishes the formula.

## Verification status

This is a written proof of the dimension formula for each power. The Lean statement records the original maximum and passed the repository's local statement checker. The complete proof is not yet verified in Lean.
