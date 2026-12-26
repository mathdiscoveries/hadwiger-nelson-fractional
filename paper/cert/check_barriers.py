"""Deterministic barrier verifier for E3 and E4 outside-Lean certificates.

Imports and executes the exact F_11^2 branch-and-bound, Weil asymptotic
threshold, and mod-49 Hensel quotient Q_{1,0} 7-row DP verification routines
directly from `../compute.py` and prints canonical sorted JSON to stdout for
SHA-256 binding.
"""

from __future__ import annotations

# Standard Library
from fractions import Fraction
import json
import pathlib
import sys

_D3_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(_D3_DIR) not in sys.path:
    sys.path.insert(0, str(_D3_DIR))

# First Party
import compute  # noqa: E402


def main() -> None:
    nv11, _, _, adj11, _, _ = compute._build_ud_fp(11)
    a11, chi11 = compute._ud_f11_exact_alpha(11, adj11)

    w_p = 3
    while (w_p + 1) ** 2 <= 36 * w_p:
        w_p += 1
    w_prime = w_p
    while not (w_prime % 4 == 3 and all(w_prime % d for d in range(2, w_prime))):
        w_prime += 1

    q10 = compute._verify_mod49_q10()

    assert nv11 == 121 and a11 == 28 and chi11 == Fraction(121, 28)
    assert w_p == 34 and w_prime == 43
    assert q10 == (343, 98, Fraction(7, 2))

    payload = {
        'schema': 'hnf-barrier-cert-v2',
        'status': 'PASS',
        'e3': {
            'f11_alpha_exact': a11,
            'f11_chi_f': str(chi11),
            'weil_threshold': w_p,
            'weil_first_prime_mod4': w_prime,
        },
        'e4': {
            'q10_verts': q10[0],
            'q10_alpha': q10[1],
            'q10_chi_f': str(q10[2]),
        },
    }
    print(json.dumps(payload, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
