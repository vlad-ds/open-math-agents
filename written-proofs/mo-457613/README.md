# A closed formula for every fixed-weight recurrence polynomial

The [MathOverflow question](https://mathoverflow.net/questions/457613/asymptotics-of-a-non-constant-order-quadratic-recurrence-relation-in-two-varia) asks two questions. This answers its second question: for any fixed positive integer $H$, what are the coefficients of $\gamma(H,n)$ as a polynomial in $n$? The formula below uses a finite set depending only on $H$. It requires no earlier values of $\gamma$. The first question in the source, about asymptotics for growing $H$, is separate.

## The formula

Let $\mathcal T_H$ be the set of rooted plane full binary trees with $H$ leaves in which the left subtree of every internal vertex has at most as many leaves as the right subtree. When the sizes agree, retain both orders if the ordered subtrees differ. Put $m=H-1$. Label the internal vertices $1,\ldots,m$ in preorder: visit the root, then the left subtree, then the right subtree. Let $L(T)$ be the permutations $w$ of these labels in which each internal child precedes its parent. Write $d(w)$ for the number of positions $j$ with $w_j>w_{j+1}$.

Then, for all integers $H\ge1$ and $n\ge0$,

$$
\gamma(H,n)=\sum_{T\in\mathcal T_H}\sum_{w\in L(T)}
\binom{n+m-1-d(w)}{m}.
$$

Here the binomial is a polynomial in $n$ and an empty product is one. In particular the answer for $0\le p\le m$ is

$$
[n^p]\gamma(H,n)=\frac1{m!}\sum_{T\in\mathcal T_H}\sum_{w\in L(T)}
 e_{m-p}\big((m-1-d(w)-j)_{0\le j<m}\big),
$$

where $e_i$ is the elementary symmetric polynomial of degree $i$. For $p>m$ the coefficient vanishes. For $H=1$ the tree is a single leaf and the value is one. The boundary case $H=0$ also has constant value one by definition.

## Proof

Give each internal vertex a level in $\{1,\ldots,n\}$, strictly increasing from child to parent. Let $F(H,n)$ count the resulting trees. At $n=0$ only the single leaf is possible. For $H\ge2$, a tree whose root has level below $n$ is counted by $F(H,n-1)$. If the root has level $n$, its subtrees can be chosen independently with levels at most $n-1$. Their sizes are $K$ and $H-K$ with $1\le K\le\lfloor H/2\rfloor$. In particular at an equal split there are $F(K,n-1)^2$ choices for the two ordered positions. Adding both cases gives exactly the source recurrence, with its $K=0$ term equal to $F(H,n-1)$. Hence $F(H,n)=\gamma(H,n)$.

Fix a tree. Sort its vertices by increasing level, using increasing preorder label to break ties. This produces some $w\in L(T)$. In that order the levels are weakly increasing and they strictly increase at every descent of $w$. Conversely a weakly increasing sequence of levels with those mandatory increases gives a valid labeling: a descendant has a larger preorder label than its ancestor, so there must be at least one descent between the two in $w$. The descendant therefore has a strictly smaller level. Ties appear in increasing label order, so the sort recovers $w$.

Subtract from each level the number of mandatory increases before its position. Stars and bars gives $\binom{n+m-1-d(w)}{m}$ sequences for this $w$. If $n\le d(w)$ and $m>0$, there are none and the binomial is zero. Summation proves the formula. Multiplying out the $m$ factors of the binomial gives the claimed coefficients.

## Example

For $H=4$ there is one chain of three internal vertices, whose extension has two descents. The other tree has a balanced root and two internal children; its two extensions have one and two descents. Consequently

$$
\gamma(4,n)=2\binom n3+\binom{n+1}3=\tfrac12 n(n-1)^2 .
$$

In general, the leading coefficient also has a smaller sum. The usual rooted-tree hook formula gives $|L(T)|=m!/\prod_v h_v$, where $h_v$ is the number of internal vertices in the subtree rooted at $v$. This follows by interleaving the two child extensions and placing the root last. Thus $[n^{H-1}]\gamma(H,n)=\sum_{T\in\mathcal T_H}\prod_v h_v^{-1}$.

The descent expansion uses the standard linear-extension proof of the order-polynomial formula. The size condition on the two children is essential to this application. This is a written proof.
