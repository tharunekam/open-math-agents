"""Rebuild one Mathlib-only candidate from exact, locally frozen source bodies."""

from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORKSPACE = ROOT.parent
SOURCES = [
    (
        WORKSPACE / "resume2-counting/FiniteGroupGeneratorBound.lean",
        "35a58cdb63aa80097e303d8be9b15040f04f087726b33d0b00b8653d05b2936e",
    ),
    (
        WORKSPACE / "resume2-counting/CoarseContainerArithmetic.lean",
        "bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652",
    ),
    (ROOT / "LinearAutomorphismCardinality.lean", None),
]

SUFFIX = r'''
namespace LinearAutomorphismSubgroupBound

universe u v

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]
variable [Finite F] [Finite V] [FiniteDimensional F V]

/-- Compose the matrix, tuple-counting, and quartic estimates with an explicit
dyadic bracket. No subgroup-counting inequality is a premise. -/
theorem card_subgroup_linearEquiv_le_of_dyadic
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hm : 1 ≤ m) (hlower : 2 ^ (m - 1) ≤ p ^ d)
    (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) := by
  letI : Finite (V ≃ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hp : 2 ≤ p := by
    simpa only [hF] using
      (LinearAutomorphismCardinality.two_le_card_field (F := F))
  have horder : Nat.card (V ≃ₗ[F] V) ≤ 2 ^ (m ^ 2) :=
    LinearAutomorphismCardinality.card_linearEquiv_le_two_pow_sq
      (F := F) (V := V) p d m hF hd hp hupper
  have hsubgroups : Nat.card (Subgroup (V ≃ₗ[F] V)) ≤
      (Nat.card (V ≃ₗ[F] V)) ^ (m ^ 2) :=
    FiniteGroupGeneratorBound.card_subgroup_le_pow_of_card_le
      (G := V ≃ₗ[F] V) (m ^ 2) horder
  exact hsubgroups.trans
    (CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound
      (Nat.card (V ≃ₗ[F] V)) m (p ^ d) horder hm hlower)

/-- The elementary `2^(64*p^d)` bound under exact field-cardinality and
dimension premises. This includes dimension zero. -/
theorem card_subgroup_linearEquiv_le_of_card_eq
    (p d : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) := by
  have hp : 2 ≤ p := by
    simpa only [hF] using
      (LinearAutomorphismCardinality.two_le_card_field (F := F))
  have hpositive : 0 < p ^ d := pow_pos (by omega) d
  obtain ⟨m, hm, hlower, hupper⟩ :=
    LinearAutomorphismCardinality.exists_dyadic_bracket (p ^ d) (by omega)
  exact card_subgroup_linearEquiv_le_of_dyadic
    (F := F) (V := V) p d m hF hd hm hlower hupper

/-- The same bound with the field cardinal and dimension written canonically. -/
theorem card_subgroup_linearEquiv_le :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤
      2 ^ (64 * (Nat.card F) ^ (Module.finrank F V)) := by
  exact card_subgroup_linearEquiv_le_of_card_eq
    (F := F) (V := V) (Nat.card F) (Module.finrank F V) rfl rfl

end LinearAutomorphismSubgroupBound
'''


def main():
    output = b"import Mathlib\n\n"
    output += (
        b"/-!\n# Finite linear automorphism subgroup count\n\n"
        b"Self-contained source candidate assembled from exact dependency bodies.\n"
        b"No compilation or kernel acceptance is claimed. See DEVELOPMENT.md.\n-/\n"
    )
    for path, expected in SOURCES:
        data = path.read_bytes()
        digest = sha256(data).hexdigest()
        if expected is not None and digest != expected:
            raise RuntimeError(f"Frozen source hash mismatch: {path.name}")
        prefix = b"import Mathlib\n"
        if not data.startswith(prefix):
            raise RuntimeError(f"Unexpected import header: {path.name}")
        output += (
            f"\n/- Begin exact body: {path.name}; SHA-256 {digest}. -/\n".encode()
            + data[len(prefix):]
            + f"\n/- End exact body: {path.name}. -/\n".encode()
        )
    output += SUFFIX.encode()
    destination = ROOT / "LinearAutomorphismSubgroupBound.lean"
    destination.write_bytes(output)
    print(f"{destination.name}: {sha256(output).hexdigest()} ({len(output)} bytes)")


if __name__ == "__main__":
    main()
