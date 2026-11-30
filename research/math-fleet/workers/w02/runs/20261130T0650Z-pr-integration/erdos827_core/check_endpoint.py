"""Check the scalar K=58 obstruction with integer arithmetic."""

from math import comb
import json


def main():
    k, delta, x, y, f, b, u, h = 58, 0, 0, 0, 0, 0, 0, 1520
    d, energy, clean, phi = 11322, 305190, 107747, 21978
    ordered, g, blocks = 22644, 1332, 6118
    m = [107747, 315981, 0, 1000, 1200, 9969]
    triple_hist = {5: 1332, 6: 6438}
    v = 3*m[2] + 4*m[3] + 3*m[4]
    induced_paths = 3*m[2] + 6*m[3] + 6*m[4]
    # 16 apices have one saturated fiber, 21 have two. Each has a
    # six-triangle fiber, and all other positive fibers have size twelve.
    partitions = [[36] + [12]*49 + [6]]*16 + [[36]*2 + [12]*46 + [6]]*21
    assert all(sum(row) == 630 for row in partitions)
    assert sum(j >= 13 for row in partitions for j in row) == k
    excess = sum(j*max(0, j-12) for row in partitions for j in row)
    assert sum(j*(j-1) for row in partitions for j in row) == energy
    assert 255078 + 864*k == energy + f
    assert excess >= 23310 + 21*delta and 38*3 <= 222+delta
    assert 46*d + energy >= 778554 and energy + 18*delta <= 803862
    assert ordered == 2*d + 2*x + 10*y == 22644-delta
    assert sum(triple_hist.values()) == comb(37,3) and sum(m) == comb(37,5)
    assert sum(j*cnt for j,cnt in triple_hist.items()) == 4*d
    assert sum(j*cnt for j,cnt in enumerate(m)) == 33*d
    assert sum(comb(j,2)*cnt for j,cnt in triple_hist.items()) == sum(
        comb(j,2)*cnt for j,cnt in enumerate(m))
    assert sum((j-5)*(j-6)//2*cnt for j,cnt in triple_hist.items()) == u
    assert v + 2*u == 5*h and clean == m[0] and h == clean+25*d-389277
    assert 2*clean + 4*ordered + phi <= energy + 23310 + 12*y
    assert phi >= 21978-2*delta-12*y-b
    assert g == 46620-4*d == 1332+2*delta+4*x+20*y and g <= 20*h
    assert 864*k >= 24642+f+2*h+21*delta+50*x+238*y+phi
    assert 8*b <= 64*x+3*v and 7*b <= 329*x+m[3]
    assert 23310 <= 3*g+induced_paths+blocks
    assert 36*blocks <= 7*(28*m[4]+12*m[3]) and blocks <= 7*(m[3]+2*x)
    assert 3*23310*14 <= (3*g+7*x)*42 + 44*14*h - 44*m[3]
    assert 9*x+400*delta+4792*y+22*f <= 18882
    # Independent per-apex fan components: 18 of the size-12 classes
    # are paths; all other classes can individually be cycles of size ≥6.
    # These classes are not asserted to partition one jointly realized K36.
    degree_one = 37*18*2
    assert degree_one == 1332+2*delta
    assert phi == 23310-degree_one-b
    return {"K": k, "delta": delta, "x": x, "y": y, "F": f, "B": b,
            "U": u, "V": v, "H": h, "D": d, "E1": energy, "EX": excess,
            "Phi": phi, "g": g, "S": blocks, "T": induced_paths,
            "triple_histogram": triple_hist, "five_set_histogram": m,
            "direct_H3_scalar_slacks": {"excess": excess-(23310+21*delta),
                "hull_for_h_equal_to_three": 222+delta-38*3,
                "weighted": 46*d+energy-778554, "fan": 803862-energy-18*delta},
            "retained_graph_inequality_slack":
                energy+23310+12*y-(2*clean+4*ordered+phi)}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
