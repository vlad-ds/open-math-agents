# Every shortest route can backtrack in the hexagonal penny packing

Joseph O’Rourke asked whether a shortest path outside the open disks of an infinite hexagonal unit-disk packing must be monotone in the direction of its endpoints. Both his hexagonal question and his question for general lattices have a negative answer. For the endpoints below, **every** shortest path moves backwards near the finish. [Original question](https://mathoverflow.net/questions/152746)

## The packing and the endpoints

Use oblique coordinates $[u,v]=(u+v/2,\sqrt3\,v/2)$ in the Euclidean plane. Put an open unit disk at each center $[2i,2j]$, for all integers $i,j$. Nearest centers are distance 2 apart. The remaining space consists of closed curvilinear triangles that meet at disk tangencies. Call each such tangency a gate. A gate is the midpoint of a nearest-center edge.

Start at $a=[1,0]=(1,0)$. The destination face is bounded by disks centered at $[-4,2],[-2,2],[-4,4]$. Write $C=[-2,2]=(-1,\sqrt3)$, and choose
$$
 b=C+(-4/5,3/5)
$$
in Cartesian coordinates. The destination is on the unit circle about $C$. Its radial angle $\theta$ satisfies $120^\circ<\theta<150^\circ$, because $-\sqrt3/2<-4/5<-1/2$ and its radial vector is in the second quadrant.

## A lower bound for all routes

The three gates of the destination face are $p=[-3,2]$, $q=[-3,3]$, and $r=[-4,3]$. A route must enter this face through one of them.

Moving between distinct gates of any one face costs at least $\pi/3$. The gates lie on a common unit disk and make a central angle of $60^\circ$. Radial projection onto that circle cannot increase the length of a curve outside the open disk. The shorter circular arc attains the lower bound and stays inside the closed face. More generally, equality in the lower bound for two points on a unit circle with angular separation less than $\pi$ forces the shorter circular arc, up to parametrization. Indeed, in polar coordinates arclength is at least the total angular variation; equality forces the radius to stay at 1 and the angle to make no reversals. This also follows for arbitrary rectifiable paths by using their arclength parametrizations.

Between consecutive distinct gates on a route the oblique coordinate $u$ changes by at most 1. This follows directly from the neighboring center directions $[2,0],[0,2],[-2,2]$ and their negatives, by taking midpoints. A rectifiable route can make only finitely many changes to a different gate because distinct gates of a face are distance 1 apart. Repeated visits to the same gate do not improve this bound. From $a$ it therefore costs at least $4\pi/3$ to reach either $p$ or $q$, and at least $5\pi/3$ to reach $r$.

There is a route to $q$ of length exactly $4\pi/3$. Take the four face arcs through the following successive gates:
$$
 [1,0],\quad [0,1],\quad [-1,2],\quad [-2,3],\quad [-3,3].
$$
The common disk centers for these four arcs are respectively $[0,0],[0,2],[-2,2],[-2,2]$. Each arc subtends $60^\circ$ and is feasible in the packing.

At $C$ the radial angles of $q$ and $p$ are $120^\circ$ and $180^\circ$. The shorter circular arc from $q$ to $b$ costs strictly less than $\pi/6$, while every continuation from $p$ to $b$ costs strictly more than $\pi/6$. A route via $r$ is already longer than the route through $q$ before its final segment. Thus a shortest route exists, and every shortest route must end with the counterclockwise arc from $q$ to $b$ about $C$.

## Why the last arc reverses direction

At its endpoint the arc has forward unit tangent $(-3/5,-4/5)$. The endpoint displacement is $b-a=(-14/5,\sqrt3+3/5)$. Their dot product is
$$
 \frac{6-4\sqrt3}{5}<0.
$$
Continuity of the tangent gives a terminal interval of strictly decreasing projection onto the line from $a$ to $b$. The disks are exactly O’Rourke’s hexagonal lattice, which also provides the counterexample to the general lattice question.

## Verification

This is the written proof for paths in the Euclidean plane. Run `python3 check_portals.py` for the independent check of the finite gate graph and exact arithmetic used above. The Lean statement passed the repository's local checker. The complete infinite-path argument has not yet been verified in Lean.
