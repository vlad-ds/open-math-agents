#!/usr/bin/env python3
"""Check the discrete portal graph and exact arithmetic in the MO 152746 witness.

This checks only the stated finite data. The accompanying analytic proof
relates all rectifiable curves in the disk complement to these data.
"""

from fractions import Fraction
import json


def axial_add(a, b):
    return a[0] + b[0], a[1] + b[1]


def axial_sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def axial_norm_sq(a):
    u, v = a
    return u * u + u * v + v * v


UNIT_STEPS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
START = (1, 0)
FACE_CENTERS = ((-4, 2), (-2, 2), (-4, 4))
P, Q, R = (-3, 2), (-3, 3), (-4, 3)
WALK = (START, (0, 1), (-1, 2), (-2, 3), Q)


def centers_at_portal(x):
    return {
        axial_add(x, step)
        for step in UNIT_STEPS
        if all(coordinate % 2 == 0 for coordinate in axial_add(x, step))
    }


def neighbors(x):
    centers = centers_at_portal(x)
    for step in UNIT_STEPS:
        y = axial_add(x, step)
        if centers & centers_at_portal(y):
            yield y


def layers(start, depth):
    """Enumerate the full ball of a fixed radius in the infinite portal graph."""
    distance = {start: 0}
    layer = {start}
    counts = [len(layer)]
    for step in range(1, depth + 1):
        layer = {b for a in layer for b in neighbors(a)} - distance.keys()
        distance.update((vertex, step) for vertex in layer)
        counts.append(len(layer))
    return distance, counts


def positive(a, b):
    """Exact sign of a + b*sqrt(3), for rational a,b when strict positivity is required."""
    a, b = Fraction(a), Fraction(b)
    if b == 0:
        return a > 0
    if a == 0:
        return b > 0
    if a > 0:
        return b > 0 or a*a > 3*b*b
    return b > 0 and 3*b*b > a*a


def quad_add(x, y):
    return x[0] + y[0], x[1] + y[1]


def quad_sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def quad_mul(x, y):
    a, b = x
    c, d = y
    return a*c + 3*b*d, a*d + b*c


def cartesian(x):
    u, v = x
    return (u + Fraction(v, 2), 0), (0, Fraction(v, 2))


def vector_sub(x, y):
    return tuple(quad_sub(a, b) for a, b in zip(x, y))


def dot(x, y):
    return quad_add(quad_mul(x[0], y[0]), quad_mul(x[1], y[1]))


def cross(x, y):
    return quad_sub(quad_mul(x[0], y[1]), quad_mul(x[1], y[0]))


def main():
    face_pairs = tuple(zip(FACE_CENTERS, FACE_CENTERS[1:] + FACE_CENTERS[:1]))
    assert all(axial_norm_sq(axial_sub(a, b)) == 4 for a, b in face_pairs)
    assert {(sum(x) // 2, sum(y) // 2) for x, y in
            (((a[0], b[0]), (a[1], b[1])) for a, b in face_pairs)} == {P, Q, R}

    directions = [axial_sub(b, a) for a, b in zip(WALK, WALK[1:])]
    assert all(axial_norm_sq(step) == 1 for step in directions)
    assert all(b in set(neighbors(a)) for a, b in zip(WALK, WALK[1:]))
    distance, counts = layers(START, 5)
    assert [distance[gateway] for gateway in (P, Q, R)] == [4, 4, 5]
    assert all(abs(step[0]) <= 1 for step in UNIT_STEPS)

    # b = C + (-4/5,3/5) lies on the circle centered at C.
    radial_b = (Fraction(-4, 5), 0), (Fraction(3, 5), 0)
    endpoint_center = FACE_CENTERS[1]
    endpoint = tuple(quad_add(a, b) for a, b in zip(cartesian(endpoint_center), radial_b))
    assert dot(radial_b, radial_b) == (1, 0)
    # The only center row within distance one of b is j=1.
    assert positive(Fraction(-8, 5), 1)  # sqrt(3)-3/5 > 1 at row j=2.
    assert positive(Fraction(-2, 5), 1)  # sqrt(3)+3/5 > 1 at row j=0.
    # On that row the nearest x coordinate besides -1 is -3.
    assert positive(*quad_sub(endpoint[0], (-2, 0)))  # b_x - (-3) > 1.

    radial_p = cartesian(axial_sub(P, endpoint_center))
    radial_q = cartesian(axial_sub(Q, endpoint_center))
    assert dot(radial_p, radial_p) == (1, 0)
    assert dot(radial_q, radial_q) == (1, 0)
    # The endpoint angle from q is strictly between 0 and pi/6.
    assert positive(*cross(radial_q, radial_b))
    assert positive(*quad_sub(dot(radial_q, radial_b), (0, Fraction(1, 2))))
    # For both acute arc angles the smaller arc has the larger dot product.
    assert positive(*dot(radial_p, radial_b))
    assert positive(*quad_sub(dot(radial_q, radial_b), dot(radial_p, radial_b)))
    # Rotate the radial vector counterclockwise by pi/2.
    tangent = quad_sub((0, 0), radial_b[1]), radial_b[0]
    tangent_projection = dot(tangent, vector_sub(endpoint, cartesian(START)))
    assert tangent_projection == (Fraction(6, 5), Fraction(-4, 5))
    assert positive(*quad_sub((0, 0), tangent_projection))

    print(json.dumps(
        {
            "scope": "discrete portal graph and exact arithmetic",
            "start": START,
            "face_centers": FACE_CENTERS,
            "layer_sizes_depth_0_to_5": counts,
            "gateway_distances": {"p": distance[P], "q": distance[Q], "r": distance[R]},
            "four_edge_route": WALK,
            "arc_cost_order": "q to b is shorter than p to b and than pi/6",
            "tangent_projection": "(6-4*sqrt(3))/5 < 0",
        },
        indent=2,
    ))


if __name__ == "__main__":
    main()
