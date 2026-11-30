import FinitePartitionExpansion
import PrimeSupportToggle

/-!
# Unconditional parity of the finite Euler coefficient model

The finite partition expansion and the actual odd-weight divisor toggle now
combine without any caller-supplied partition, pairing, or auxiliary-prime
assumptions. The only remaining identity for the catalogue formula is the
identification of its cyclotomic coefficient pair with this finite Euler model.
The last theorem states that identity explicitly as a hypothesis; it does not
claim that the cyclotomic bridge has already been proved.

Separate draft, pending native Lean compilation.
-/

open scoped BigOperators

namespace OMA.Research.A086811

noncomputable section

def finiteEulerPairCoefficient (n d : ℕ) : ℤ :=
  (finiteEulerProduct n (fun i => moebiusExponent d (i.val + 1)) +
    finiteEulerProduct n (fun i => -moebiusExponent d (i.val + 1))).coeff n

/-- The exact finite coefficient model has even total on the actual divisor
slice for every n >= 5. The avoided prime may depend on the partition. -/
theorem two_dvd_finiteEulerPair_odd_slice (n : ℕ) (hn : 5 ≤ n) :
    (2 : ℤ) ∣ ∑ d ∈ oddWeightDivisors (n * primorial n),
      finiteEulerPairCoefficient n d := by
  apply two_dvd_sum_of_partition_expansion
    (oddWeightDivisors (n * primorial n)) (partitionVectors n)
    (finiteEulerPairCoefficient n)
    (fun d m => symmetrizedContribution (multiplicitySupport m)
      (fun i => moebiusExponent d (i.val + 1)) (fun i => (m i).val))
  · intro d hd
    exact finiteEulerPair_coeff_partition_sum n
      (fun i => moebiusExponent d (i.val + 1))
  · intro m hm
    exact two_dvd_odd_slice_partition n hn (multiplicitySupport m)
      (fun i => i.val + 1) (fun i => (m i).val)
      (fun i hi => Nat.succ_pos i.val)
      (fun i hi => (mem_multiplicitySupport_iff m i).mp hi)
      (partition_weight_on_support m hm)

/-- A precise remaining obligation: identify the actual cyclotomic coefficient
pair with the finite Euler model on the odd-weight slice. The hypothesis is
not discharged or asserted by this module. -/
theorem scaledCyclotomic_is_int_of_finiteEuler_expansion (n q : ℕ) (hn : 5 ≤ n)
    (hexpand : ∀ d ∈ oddWeightDivisors (n * primorial n),
      cyclotomicPair n q d = finiteEulerPairCoefficient n d) :
    ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ) := by
  apply scaledCyclotomic_is_int_of_odd_slice n q
  have heq : cyclotomicOddWeightSum n q =
      ∑ d ∈ oddWeightDivisors (n * primorial n), finiteEulerPairCoefficient n d := by
    unfold cyclotomicOddWeightSum
    exact Finset.sum_congr rfl hexpand
  rw [heq]
  exact two_dvd_finiteEulerPair_odd_slice n hn

end

end OMA.Research.A086811
