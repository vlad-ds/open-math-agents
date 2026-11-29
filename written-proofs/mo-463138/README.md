# Exchanging groups of pairs in a matroid

The 2024 matroid parity question on MathOverflow asks whether one can split a feasible family $X$ of pairs into $k$ groups and exchange each group into another feasible family $Y$, while removing each pair of $Y$ in at most two groups and removing at most $2k$ pairs twice. A family of pairs is feasible when the union of its elements is independent in the matroid. [Original question and author’s clarification](https://mathoverflow.net/questions/463138/a-matroid-parity-exchange-property)

**Answer for the partition specified in the question.** Yes. If $1\le k\le |X|$, one can use $k$ nonempty groups and at most $2(k-1)$ doubled pairs. This covers the author’s clarified case $|X|=|Y|=m$ with $k\mid m$ and $m>0$. There is no cardinality requirement on the individual $X_i$ in the displayed conditions. Our construction uses one large group and $k-1$ singleton groups. The stronger variant that prescribes equal group sizes for arbitrary $m/k$ remains a separate question.

**Element exchange lemma.** Suppose $U,V$ are disjoint bases of a finite matroid $M$ of rank $d$. Given a partition $U=U_1\sqcup\cdots\sqcup U_k$, one can partition $V=B_1\sqcup\cdots\sqcup B_k$ so that $(V\setminus B_i)\cup U_i$ is a basis for every $i$. This is the dual form of the Greene–Magnanti partition exchange theorem, applied after restricting to $U\cup V$. In the dual matroid $U$ and $V$ are complementary bases. Exchange out the prescribed $U_i$ and take complements to get the assertion. In particular $|B_i|=|U_i|$. [Greene and Magnanti, *Some Abstract Pivot Algorithms*](https://doi.org/10.1137/0129045) · [Statement of the partition exchange theorem](https://doi.org/10.1112/blms.12808)

**Proof for pairs.** Write $E(X)$ and $E(Y)$ for the sets of individual elements in the two families. Make disjoint labeled copies of the ground set, as parallel extensions of the original matroid. A set of copies is independent exactly when its original elements are distinct and independent. Extend $E(X)$ in the first copy to a basis $U$, and $E(Y)$ in the second copy to a basis $V$. This works even if original pairs or elements belong to both families.

Choose $k-1$ distinct pairs of $X$. Put each chosen pair alone in one of $X_2,\ldots,X_k$; put all remaining pairs of $X$ in $X_1$. In the element partition of $U$, put any added basis elements in $U_1$ and otherwise use both elements of each pair belonging to the corresponding $X_i$. Apply the lemma to obtain $B_i\subseteq V$.

Define $Y_i$ to be the pairs of $Y$ having at least one element in $B_i$. Then the elements of $(Y\setminus Y_i)\cup X_i$ come from a subset of the basis $(V\setminus B_i)\cup U_i$. They are independent in the original matroid. Each pair of $Y$ belongs to at least one and at most two removal groups because the $B_i$ partition the individual elements of $V$. For a pair that occurs twice, at least one of its elements belongs to a block $B_i$ with $i\ge2$. Distinct doubled pairs contribute distinct elements there. These blocks together have size
$$
\sum_{i=2}^k |B_i|=\sum_{i=2}^k |U_i|=2(k-1).
$$
This proves the bound and all the required exchange conditions.
