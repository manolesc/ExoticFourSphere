import MonopoleEquations.ConnectionsAndCurvature.BundleRestrictionConstruction
open scoped Quaternion ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
namespace BundleRestriction
variable {r s : ℕ}

theorem central_eq_of_mul_eq_of_factorwise_conj {A Bc C A1 B1 C1 Z Z1 : SpinGaugeMonoid r s} {ga gb gc : GaugeAmbientAlgebra r s}
    (hZ : ∀ k, Z * k = k * Z) (hC : C ∈ unitary (SpinGaugeMonoid r s)) (hC1 : C1 ∈ unitary (SpinGaugeMonoid r s))
    (hgc : gc ∈ unitary (GaugeAmbientAlgebra r s))
    (e1 : ga * A.2.2 = A1.2.2 * gb) (e2 : gb * Bc.2.2 = B1.2.2 * gc) (e3 : ga * C.2.2 = C1.2.2 * gc)
    (s1 : A1.1 = A.1 ∧ A1.2.1 = A.2.1) (s2 : B1.1 = Bc.1 ∧ B1.2.1 = Bc.2.1)
    (s3 : C1.1 = C.1 ∧ C1.2.1 = C.2.1)
    (hB : A * Bc = Z * C) (h1 : A1 * B1 = Z1 * C1) : Z1 = Z := by
  have hZa : ∀ g : GaugeAmbientAlgebra r s, g * Z.2.2 = Z.2.2 * g := fun g =>
    (congrArg (fun k : SpinGaugeMonoid r s => k.2.2) (hZ (1, 1, g))).symm
  have k1 : A1.2.2 * B1.2.2 = Z1.2.2 * C1.2.2 := congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h1
  have k0 : A.2.2 * Bc.2.2 = Z.2.2 * C.2.2 := congrArg (fun k : SpinGaugeMonoid r s => k.2.2) hB
  have hC1g : C1.2.2 * gc ∈ unitary (GaugeAmbientAlgebra r s) :=
    mul_mem (map_mem_unitary (fun k : SpinGaugeMonoid r s => k.2.2) (fun _ _ => rfl) (fun _ => rfl) rfl hC1) hgc
  have G : Z1.2.2 * (C1.2.2 * gc) = Z.2.2 * (C1.2.2 * gc) := by
    calc Z1.2.2 * (C1.2.2 * gc) = (A1.2.2 * B1.2.2) * gc := by rw [k1, mul_assoc]
    _ = (A1.2.2 * gb) * Bc.2.2 := by rw [mul_assoc, ← e2, mul_assoc]
    _ = ga * (A.2.2 * Bc.2.2) := by rw [← e1, mul_assoc]
    _ = (ga * Z.2.2) * C.2.2 := by rw [k0, mul_assoc]
    _ = Z.2.2 * (C1.2.2 * gc) := by rw [hZa, mul_assoc, e3]
  have g3 := mul_right_cancel_of_mem_unitary hC1g G
  have u1 : C.1 ∈ unitary ℍ := map_mem_unitary (fun k : SpinGaugeMonoid r s => k.1) (fun _ _ => rfl) (fun _ => rfl) rfl hC
  have u2 : C.2.1 ∈ unitary ℍ :=
    map_mem_unitary (fun k : SpinGaugeMonoid r s => k.2.1) (fun _ _ => rfl) (fun _ => rfl) rfl hC
  have k1a : A1.1 * B1.1 = Z1.1 * C1.1 := congrArg (fun k : SpinGaugeMonoid r s => k.1) h1
  have k0a : A.1 * Bc.1 = Z.1 * C.1 := congrArg (fun k : SpinGaugeMonoid r s => k.1) hB
  have k1b : A1.2.1 * B1.2.1 = Z1.2.1 * C1.2.1 := congrArg (fun k : SpinGaugeMonoid r s => k.2.1) h1
  have k0b : A.2.1 * Bc.2.1 = Z.2.1 * C.2.1 := congrArg (fun k : SpinGaugeMonoid r s => k.2.1) hB
  rw [s1.1, s2.1, s3.1, k0a] at k1a
  rw [s1.2, s2.2, s3.2, k0b] at k1b
  have g1 := mul_right_cancel_of_mem_unitary u1 k1a
  have g2 := mul_right_cancel_of_mem_unitary u2 k1b
  exact Prod.ext g1.symm (Prod.ext g2.symm g3)

end BundleRestriction
end MonopoleEquations
