"""Independent finite checks for Room B. Run with Python 3, no packages."""
from math import cos, pi, sin, sqrt

# A phase hides iff the rows (cos(m theta), sin(m theta)) have rank < 2.
# Compare directly with the integer rule. The finite sweep is a control.
for n in range(1, 25):
    for m in range(1, 73):
        rows = [(cos(2*pi*m*j/n), sin(2*pi*m*j/n)) for j in range(n)]
        a, b = rows[0]
        det = max(abs(a*y-b*x) for x, y in rows)
        assert (det < 1e-10) == (2*m % n == 0)
        if det >= 1e-10:
            values = [0.6*x-0.8*y for x, y in rows]
            assert abs(sum(values)/n) < 1e-10
            assert abs(sum(v*v for v in values)/n - 0.5) < 1e-10
print("Rank and mean-square checks passed on 1,728 (N, m) pairs.")

for n in (5, 6):
    print(n, "probes, sin(3 theta)", [round(sin(6*pi*j/n), 6) for j in range(n)])

# Evaluate the fifth angle directly, independently of the small-angle formula.
alpha = pi*(3-sqrt(5))
assert 161**2 - 5*72**2 == 1
delta = 1/(161+72*sqrt(5))
phase = -pi*delta/2
angles = [j*pi/2 for j in range(4)] + [alpha]
values = [sin(72*theta+phase) for theta in angles]
assert max(abs(v-sin(phase)) for v in values) < 1e-12
tol = 1/400
for v in values:
    common = v/2
    assert abs(common) <= tol and abs(common-v) <= tol
print("Four probes plus golden offset, m=72", [round(v, 10) for v in values])
print("Largest midpoint error", max(map(abs, values))/2, "tolerance", tol)
