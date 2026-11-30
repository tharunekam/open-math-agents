#!/usr/bin/env python3
"""Build the standalone fixed-standard-space primitive affine research candidate.
No Lean invocation, network operation, or external write is performed.
"""
from pathlib import Path
import hashlib
BASE = Path(__file__).resolve().parent
COMPONENTS = [
    (BASE.parent / "resume2-primitive" / "PrimitiveSolubleAffine.lean",
     "d81532194c8499f4b465180db840a9d2c404ba6564c1dec43db0a66ad2045205"),
    (BASE / "StandardAffineCoordinates.lean", '8a1abb2838ed24ef0a00ef614d1b44d3be8b0056e6d14009d70d6976ccca0cbc'),
    (BASE / "PrimePowerPresentation.lean", 'fec4bf0d94efbd0c29a801a35166a58b01246b083bb6bd34aa8c03be1718ce81'),
]
EXTENSION = '\nnamespace StandardAffineCoordinates\n\n/-- Primitive soluble actions use a fixed standard vector space for their degree. -/\ntheorem primitive_soluble_standard_model\n    {α : Type*} [Fintype α] [Nontrivial α]\n    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]\n    (hprim : PrimitiveSolubleAction.IsPrimitive D) (x₀ : α) :\n    ∃ (p : ℕ) (hp : Fact p.Prime) (d : ℕ),\n      letI : Fact p.Prime := hp\n      ∃ (E : (Fin d → ZMod p) ≃ α)\n        (A : D →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))),\n        1 ≤ d ∧ Fintype.card α = p ^ d ∧ E 0 = x₀ ∧\n        Function.Injective (fun g : D => (E.symm ((g : Equiv.Perm α) x₀), A g)) ∧\n        Group.IsSolvable A.range ∧\n        ∀ (g : D) (x : Fin d → ZMod p),\n          E.symm ((g : Equiv.Perm α) (E x)) = E.symm ((g : Equiv.Perm α) x₀) + A g x := by\n  obtain ⟨p, hp, N, hcomm, hpow, hrep⟩ :=\n    PrimitiveSolubleAction.exists_primitive_soluble_affine_coordinates D hprim x₀\n  letI : Fact p.Prime := hp\n  letI : CommGroup N := TranslationNormalizerAffine.commGroupOfCommuting D N hcomm\n  letI : Module (ZMod p) (Additive N) :=\n    TranslationNormalizerAffine.primeTorsionModule p\n      (fun a : Additive N => hpow (Additive.toMul a))\n  obtain ⟨e, L, hN, hN_ne, he₀, hd, hcard, hinj, hsolv, hformula⟩ := hrep\n  letI : FiniteDimensional (ZMod p) (Additive N) :=\n    FiniteDimensional.of_finrank_pos (by omega)\n  obtain ⟨E, A, hE, hAinj, hAsolv, hAformula⟩ :=\n    exists_standard_affine_coordinates (ZMod p) (Additive N)\n      D x₀ e L he₀ hinj hformula\n  exact ⟨p, hp, Module.finrank (ZMod p) (Additive N), E, A,\n    hd, hcard, hE, hAinj, hAsolv, hAformula⟩\n\nend StandardAffineCoordinates\n'

def checked_body(path, expected):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected, str(path)
    prefix = b"import Mathlib\n"
    assert raw.startswith(prefix), str(path)
    return raw[len(prefix):]

body = b"import Mathlib\n\n/-! Complete standard-coordinate research bundle; uncompiled. -/\n"
for path, expected in COMPONENTS:
    body += b"\n" + checked_body(path, expected)
body += b"\n" + EXTENSION.encode()
output = BASE / "PrimitiveStandardAffine.lean"
output.write_bytes(body)
print(output.name)
print("bytes", len(body), "lines", len(body.splitlines()))
print("sha256", hashlib.sha256(body).hexdigest())
print("git_blob", hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest())
