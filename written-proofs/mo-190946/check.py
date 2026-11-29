"""Independent numerical audit of both greedy cuts using a generic convex polygon."""

from bisect import bisect_right
from itertools import pairwise
from math import dist, isclose, sqrt


def area(vertices):
    twice = sum(a[0] * b[1] - a[1] * b[0]
                for a, b in pairwise(vertices + vertices[:1]))
    return abs(twice) / 2


class Boundary:
    def __init__(self, vertices):
        self.vertices = vertices
        self.breaks = [0]
        for a, b in pairwise(vertices + vertices[:1]):
            self.breaks.append(self.breaks[-1] + dist(a, b))
        self.length = self.breaks[-1]

    def point(self, s):
        s %= self.length
        i = bisect_right(self.breaks, s) - 1
        a, b = self.vertices[i], self.vertices[(i + 1) % len(self.vertices)]
        t = (s - self.breaks[i]) / (self.breaks[i + 1] - self.breaks[i])
        return tuple(x + t * (y - x) for x, y in zip(a, b))

    def piece(self, start):
        stop = start + self.length / 2
        inside = []
        for lap in (0, self.length):
            inside.extend(v for s, v in zip(self.breaks, self.vertices)
                          if start < s + lap < stop)
        return [self.point(start), *inside, self.point(stop)]

    def largest_piece(self):
        # Between events both endpoints move affinely on fixed edges.
        # The shoelace area is a quadratic in the starting arclength.
        events = {0, self.length}
        for s in self.breaks:
            events.add(s)
            events.add((s - self.length / 2) % self.length)
        candidates = []
        for left, right in pairwise(sorted(events)):
            if right - left < 1e-12:
                continue
            a, b, c = (area(self.piece(s)) for s in (left, (left + right)/2, right))
            candidates.append(left)
            quad = 2 * (a + c - 2 * b)
            linear = c - a - quad
            if quad < -1e-12:
                t = -linear / (2 * quad)
                if 0 < t < 1:
                    candidates.append(left + t * (right - left))
        return max((self.piece(s) for s in candidates), key=area)


def main():
    h = sqrt(99)/10
    vertices = [(0, 0), (1.1, 0), (1, h), (0.1, h)]
    first = Boundary(vertices).largest_piece()
    greedy = area(Boundary(first).largest_piece()) / area(vertices)
    triangle = [(0, 0), (1, 0), (0.1, h)]
    assert isclose(dist(triangle[0], triangle[1]) + dist(triangle[0], triangle[2]),
                   Boundary(vertices).length / 2)
    scale = Boundary(triangle).length / 4
    alternative = area([(scale*x, scale*y) for x, y in triangle]) / area(vertices)
    assert isclose(greedy, 450241/1600000, abs_tol=1e-12)
    assert isclose(alternative, (2 + sqrt(9/5))**2 / 32, abs_tol=1e-12)
    print(f"Final area fractions: greedy {greedy:.12f}, alternative {alternative:.12f}.")


if __name__ == "__main__":
    main()
