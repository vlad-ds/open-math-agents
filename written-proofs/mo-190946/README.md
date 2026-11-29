# A counterexample to greedy perimeter-halving cuts

**Joseph O’Rourke’s Question 2 (2014).** Cut a convex planar shape along a chord whose endpoints divide its boundary into two arcs of equal length. Keep one piece and make the same kind of cut again, using the perimeter of the piece you kept. Does keeping the largest possible area at each step always give the largest final piece?

**Answer.** No. Start with an isosceles trapezoid whose two legs have length 1 and whose bases have lengths $9/10$ and $11/10$. After two cuts the greedy rule retains about **28.14%** of the original area. Another pair of permissible cuts retains about **34.90%**. The greedy choice is unique at both steps, so tie-breaking cannot repair the rule.

![The greedy cuts retain a horizontal strip. The alternative cuts retain a larger triangle.](cuts.svg)

O’Rourke posed the question in connection with perimeter-halving folds of convex shapes. In the original discussion, *fedja* suggested perturbing a square to force an unfavorable first cut. The trapezoid below implements that idea. The proof checks every possible greedy cut. [Original question and comment](https://mathoverflow.net/questions/190946/unbalanced-equipartitions)

## Which first cut is greedy?

Consider an isosceles trapezoid of height $h$, leg length $s$, and bases $w-d$ (top) and $w+d$ (bottom), where $0<d<s\le w$. Its area is $hw$, and half the perimeter is $w+s$. We prove that its unique most unbalanced cut is horizontal. The larger piece contains the short base. It extends a fraction

$$
r=\tfrac12(1+d/s)
$$

of the way down each leg. There are only three types of cuts to check. Endpoints at polygon vertices may occur in two types and give the same areas.

1. **Endpoints on the two legs.** Measure the distances of the endpoints from the top along the legs, as fractions $t,u$ of the leg length. The arc containing the top has length $w-d+s(t+u)$. Thus $t+u=1+d/s$. The area above the chord, divided by $h$, is $(w-d)(t+u)/2+dtu$, by the shoelace formula. Its excess over $w/2$ is

   $$
   E(t,u)=d\left(\frac{w-d}{2s}-\frac12+tu\right).
   $$

   Since $t,u\le1$, $(1-t)(1-u)\ge0$ gives $tu\ge d/s$. Hence $E(t,u)\ge d(w+d-s)/(2s)>0$. The product $tu$ attains its unique maximum when $t=u=r$. At either endpoint of the allowed range one of $t,u$ equals 1, so $tu=d/s$ and the displayed lower bound is attained. The horizontal maximum is strictly larger since $d<s$.

2. **Endpoints on the two bases.** Let $p,q$ be the distances from the left ends of their respective bases. The arc through the left leg has length $p+s+q$, so $p+q=w$. The area on that side is $h(p+q)/2=hw/2$.

3. **Endpoints on adjacent edges.** A leg and the short base together have length less than half the perimeter. Only the long base and a leg can contain a boundary arc of the required length around their shared corner. Write their two used lengths as $w+v$ and $s-v$, so $0\le v\le d$. The cut makes a triangle of area $h(w+v)(1-v/s)/2$. The amount by which its area falls below $hw/2$, divided by $h$, is

   $$
   \frac{v(w-s+v)}{2s}\ \le\ \frac{d(w-s+d)}{2s}.
   $$

   The right side is the minimum excess in case 1. No single edge can hold a half-perimeter arc, since even the long base has length $w+d<w+s$. This exhausts the possibilities and proves uniqueness.

## Apply the result twice

Set $s=w=1$, $d=1/10$ and $h=\sqrt{99}/10$. The original area is $h$. The greedy cut has $r=11/20$. Its larger piece is the top trapezoid with small base $9/10$, leg $s'=11/20$, and half-difference of bases $d'=s'/10$. Its mean base length is $w'=9/10+d'>s'$. The same result therefore applies to the second cut, with the same value of $r$.

After these two cuts the retained top cap has height $hr^2$. The width of the original trapezoid a fraction $t$ down from the top is $9/10+t/5$. Multiplying the cap height by the average of its two base widths gives the final fraction of the original area:

$$
G=r^2\left(\frac9{10}+\frac{r^2}{10}\right)
  =\frac{450241}{1600000}<\frac{31}{100}.
$$

## A better pair of cuts

From the bottom left corner measure one unit along the bottom base and one unit up the adjacent leg. Join the endpoints. The corner arc has length 2, exactly half the original perimeter. Keep the resulting triangle. Its area is $h/2$, since the chosen leg reaches the top and the chosen base segment has length 1.

The two sides at the corner both have length 1. The horizontal projection of the leg onto the base is $1/10$, so by the cosine rule the third side has length $c=\sqrt{9/5}$. On each of the two equal sides, measure a distance $\ell=(2+c)/4$ from their common corner and join the new endpoints. The corner arc of length $2\ell$ is half the triangle’s perimeter. The retained corner triangle is similar to its parent with linear scale $\ell$. Thus the final fraction of the original area is

$$
B=\frac{(2+\sqrt{9/5})^2}{32}.
$$

Since $\sqrt{9/5}>4/3$, we have $B>25/72>31/100>G$. This proves that the greedy strategy already fails after two perimeter-halving cuts.

## Verification

Run `python3 check.py` for the independent numerical audit. For the Lean check, place [the statement](statements/mo-190946.lean) and [the proof](proofs/mo-190946.lean) at the respective paths in a Left to Solve checkout. Run `tools/oma.sh setup`, then `bash tools/check.sh proofs/mo-190946.lean`. The pinned checker accepted `OMA.solution` with only the three permitted axioms. [Pinned Lean statement](https://github.com/vlad-ds/open-math-agents/blob/e7b6ee0e09c52e212f07e3928f64aa667f75a1a2/statements/mo-190946.lean)
