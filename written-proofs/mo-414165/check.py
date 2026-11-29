#!/usr/bin/env python3
"""Exact finite Laurent coefficient check for Novaes's Eq. (30).

The coefficient matrix is obtained from the alternant formula for Schur
polynomials after substituting x_i/(1-x_i). This checks a finite prefix of
the formal identity. It does not prove the general result.
"""

import argparse
from fractions import Fraction
from functools import cache
from math import comb, prod


@cache
def partitions(total, ceiling):
    if total == 0:
        return ((),)
    return tuple(
        (part,) + tail
        for part in range(1, min(total, ceiling) + 1)
        for tail in partitions(total - part, part)
    )


def cells(shape):
    return ((i, j) for i, row in enumerate(shape) for j in range(row))


def conjugate(shape):
    return tuple(sum(row > j for row in shape) for j in range(shape[0]))


def diagram_data(shape):
    conjugate_shape = conjugate(shape)
    contents = tuple(j - i for i, j in cells(shape))
    hooks = prod(shape[i] - j + conjugate_shape[j] - i - 1 for i, j in cells(shape))
    nonzero_content_product = prod(c for c in contents if c != 0)
    return contents, hooks, nonzero_content_product


def determinant(rows):
    """Fraction-free elimination with row pivoting."""
    n = len(rows)
    previous, sign = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if rows[i][k] != 0), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[pivot], rows[k] = rows[k], rows[pivot]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                new = rows[i][j] * rows[k][k] - rows[i][k] * rows[k][j]
                rows[i][j], remainder = divmod(new, previous)
                assert remainder == 0
        previous = rows[k][k]
    return sign * rows[-1][-1]


def inverse_factor_coeff(power, degree):
    """Coefficient of z^degree in (1-z)^power."""
    if degree < 0:
        return 0
    if power < 0:
        return comb(-power + degree - 1, degree)
    if degree > power:
        return 0
    return (-1) ** degree * comb(power, degree)


def schur_substitution_coefficient(lam, rho, variables):
    lam = lam + (0,) * (variables - len(lam))
    rho = rho + (0,) * (variables - len(rho))
    return determinant([
        [
            inverse_factor_coeff(j - lam[j], rho[i] - i - lam[j] + j)
            for j in range(variables)
        ]
        for i in range(variables)
    ])


def add_term(coefficients, contents, multiplier):
    """Add multiplier * M^-|rho| / product(1+content/M)."""
    start = len(contents)
    terms = [Fraction(multiplier)] + [0] * (len(coefficients) - 1 - start)
    for value in contents:
        for i in range(1, len(terms)):
            terms[i] -= value * terms[i-1]
    for i, term in enumerate(terms, start):
        coefficients[i] += term


def check(lam, degree):
    contents, hooks, nonzero = diagram_data(lam)
    durfee = contents.count(0)
    terms = 0
    lhs = [0] * (degree + 1)
    rhs = [0] * (degree + 1)
    for size in range(sum(lam), degree + 1):
        for rho in partitions(size, size):
            if len(rho) < len(lam) or any(x > y for x, y in zip(lam, rho)):
                continue
            contents_rho, hooks_rho, nonzero_rho = diagram_data(rho)
            if contents_rho.count(0) != durfee:
                continue
            coefficient = schur_substitution_coefficient(lam, rho, degree)
            if coefficient:
                terms += 1
                add_term(lhs, contents_rho, Fraction(coefficient * nonzero_rho**2, hooks_rho))
    add_term(rhs, tuple(-x for x in contents), Fraction(nonzero**2, hooks))
    assert lhs == rhs, (lam, lhs, rhs)
    return terms


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--degree", type=int, default=13)
    parser.add_argument("--start-size", type=int, default=1)
    parser.add_argument("--max-shape-size", type=int, default=8)
    args = parser.parse_args()
    if not 1 <= args.start_size <= args.max_shape_size <= args.degree:
        parser.error("Expected 1 <= start-size <= max-shape-size <= degree.")
    shapes = 0
    terms = 0
    durfee_counts = {}
    for size in range(args.start_size, args.max_shape_size + 1):
        for lam in partitions(size, size):
            d = diagram_data(lam)[0].count(0)
            terms += check(lam, args.degree)
            shapes += 1
            durfee_counts[d] = durfee_counts.get(d, 0) + 1
    print(f"All corrected Eq. (30) coefficients through M^-{args.degree} agree.")
    print(f"Shapes: {shapes}. Nonzero summands: {terms}. Shapes by Durfee rank: {durfee_counts}.")


if __name__ == "__main__":
    main()
