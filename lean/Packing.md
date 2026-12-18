# The five-point packing argument used in Lean

The bound is classical. See R. L. Graham and N. J. A. Sloane, [Penny-packing and two-dimensional codes](https://doi.org/10.1007/BF02187775), Theorem 1. This note explains the proof in this package and in Section 6 of the revised paper. All decimals below denote rational numbers.

For five points at pairwise distances at least one, put $M=\sum |P_i|^2$. The goal is $M\ge17/5$. Suppose a counterexample exists. Minimize $M$ over all separated configurations. One can restrict to a closed ball of radius two in the maximum norm, since a point outside that ball already gives $M>4$. The minimizer has centroid zero by translation. The ten squared distances therefore sum to $5M<17$.

## Why each point has two contacts

Join two vertices if their distance is exactly one. For each vertex $P$ of radius $r$ we have

$$
4\le\sum_{Q\ne P}|Q-P|^2=M+5r^2,\qquad
M\ge 2+\tfrac54 r^2.
$$

The second estimate uses the four-point bound about the remaining centroid $-P/4$. For that bound, take affine dependence coefficients $\lambda_i$ of four points, normalized to have sum of squares one. Expanding yields $\sum_{i<j}\lambda_i\lambda_j(d_{ij}^2-1)=1/2$. Every product of two coefficients is at most $1/4$ by Cauchy–Schwarz and $\sum\lambda_i=0$. Hence the six squared distances sum to at least eight, proving the bound of two. The Lean proof clears the normalization factor.

We obtain $0.12<r^2<1.12$. A vertex without a contact could move inward. If $P$ has only one contact $Q$, let $u=P-Q$. Both directions perpendicular to $u$ preserve feasibility for sufficiently small moves, since the contact distance increases and the other inequalities are strict. Minimality makes $P$ parallel to $u$. Thus $P=au$, $Q=(a-1)u$, and the annulus forces $0.34\le a\le0.66$.

In coordinates along and perpendicular to $u$, the three other points satisfy

$$
x^2+y^2\le1.12,\qquad (x-a)^2+y^2\ge1,\qquad (x+1-a)^2+y^2\ge1.
$$

These imply $|x|\le0.43$ by subtracting the first bound from each distance inequality and checking the endpoints of the interval for $a$. Taking respective weights $1-a,a$ in the two distance inequalities gives $x^2+y^2\ge1-a(1-a)\ge0.75$. Hence $0.75\le |y|\le1.06$. Two points have the same sign of $y$, and their squared distance is at most $0.86^2+0.31^2<1$. This excludes a single contact.

## Three possible subgraphs

A graph of minimum degree two has a cycle. Take a longest one.

* A cycle of length five is treated below.
* For length four, the fifth vertex has at least two neighbors on the cycle. Adjacent neighbors yield a five-cycle. Opposite neighbors yield a copy of $K_{2,3}$, impossible because two distinct unit circles have at most two common points.
* For length three, the two outside vertices must be adjacent, since an outside vertex touching two triangle vertices gives a four-cycle. Each outside vertex must touch the triangle. Distinct attachments yield a five-cycle. A shared attachment gives two triangles with a common vertex.

The formal proof expresses this finite graph implication in propositional logic, with ten propositions for the possible edges. The geometric inequalities below apply to all configurations realizing each subgraph.

For two triangles sharing a vertex, place that vertex at zero and call the other unit vectors $B,C,D,E$, with $B\cdot C=D\cdot E=1/2$. Set $U=B+C$. For $Z=D,E$, put $p=U\cdot Z$ and $q=(B-C)\cdot Z$. Orthogonality gives $p^2+3q^2=3$. Separation gives $p\pm q\le1$. Thus $p\le1$ and $3\le p^2+3(1-p)^2$, forcing $p\le0$. If $p_1,p_2$ are the two projections, the Gram identity gives $p_1^2+p_2^2-p_1p_2=9/4$, so $p_1+p_2\le-3/2$. The ten squared distances sum to $14-2(p_1+p_2)\ge17$.

## The shortest diagonal of a cycle of five unit edges

The five diagonals must have squared lengths summing to less than twelve. Choose a shortest diagonal $AC$ of length $d$. Then $1\le d\le\sqrt{2.4}<1.55$. Use coordinates

$$
A=(0,0),\quad B=(d/2,b),\quad C=(d,0),\quad D=(d-p,y),\quad E=(q,z).
$$

Write $L=d-p-q$. Unit lengths give

$$
b^2=1-d^2/4,\qquad p^2+y^2=q^2+z^2=1,\qquad L^2+(y-z)^2=1.
$$

Since $AD,CE\ge d$, we have $p,q\le 1/(2d)\le1/2$. Also $p+q=d-L\ge0$, so $|p|,|q|\le1/2$ and $0\le L\le1$. In particular $y^2,z^2\ge3/4$, and $|y-z|\le1$ implies $yz>0$.

**Horizontal contribution.** Both $|y|$ and $|z|$ are in $[0.86,1]$. Thus $|y-z|\le0.14$, $L\ge0.98$ and $d-L\le0.6$. Now

$$
(y-z)(y+z)=(q-p)(d-L),\qquad (y+z)^2\ge3.
$$

It follows that $3(1-L)\le3(1-L^2)\le(d-L)^2\le0.6(d-L)$. Rearranging gives $1-L\le(d-1)/4$. Since $d\le2$,

$$3dL\ge3+1.5(d-1).$$

**Vertical contribution.** Put $H=1.5-0.75(d-1)>0$. Squaring and using $1\le d\le1.55$ gives $|2by|,|2bz|\ge\sqrt{3(1-d^2/4)}\ge H$. The two products have the same sign. From $BD,BE\ge d$ we get

$$2by+2bz\le4-2d^2-d(p+q)\le4-2d^2<2H.$$

They must both be negative. Consequently $-2b(y+z)\ge 3-1.5(d-1)$.

Expanding the five squared diagonals now gives

$$
AC^2+AD^2+CE^2+BD^2+BE^2
=6+3dL-2b(y+z)\ge12.
$$

This contradiction closes the last case. The argument does not require the contact cycle to be given in convex hull order.
