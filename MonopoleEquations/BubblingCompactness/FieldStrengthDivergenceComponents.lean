import MonopoleEquations.BubblingCompactness.FieldStrengthDivergence
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDivergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : LocalConfiguration r s V}

section
variable (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ) (hBi : FieldStrengthCyclicIdentity) (hD : D.IsSmooth) {x : RealFourSpace}
  (hx : x ∈ D.domain) (hF : ∀ i j, DifferentiableAt ℝ (D.fieldStrengthComponent i j) x)
include hbr hBi hD hx hF

theorem divergenceFieldStrength_zero_eq : divergenceFieldStrength D 0 x = -covariantDerivAlong D.frame (adjointConnection D.potential) 1 (selfDualComponent D 0) x - covariantDerivAlong D.frame (adjointConnection D.potential) 2 (selfDualComponent D 1) x
    - covariantDerivAlong D.frame (adjointConnection D.potential) 3 (selfDualComponent D 2) x + cyclicStructureTerm D 1 2 3 x := by
  have hadd : ∀ a b c d f, covariantDerivAlong D.frame (adjointConnection D.potential) a (fun y => D.fieldStrengthComponent b c y + D.fieldStrengthComponent d f y) x =
      covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b c) x + covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent d f) x :=
    fun a b c d f => covariantDerivAlong_add a (hF b c) (hF d f)
  have sw : ∀ a b c, covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent c b) x = -covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b c) x :=
    fun a b c => covariantDerivAlong_fieldStrength_swap hbr a b c x
  have dg : ∀ a b, covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b b) x = 0 := fun a b => covariantDerivAlong_fieldStrength_self hbr a b x
  simp only [divergenceFieldStrength, Fin.sum_univ_four, selfDualComponent_zero_eq, selfDualComponent_one_eq, selfDualComponent_two_eq, hadd, dg]
  rw [← covariantDerivAlong_fieldStrength_cyclic_sum_eq hBi hD hx 1 2 3, sw _ 0 1, sw _ 0 2, sw _ 0 3]
  abel

theorem divergenceFieldStrength_one_eq : divergenceFieldStrength D 1 x = covariantDerivAlong D.frame (adjointConnection D.potential) 0 (selfDualComponent D 0) x - covariantDerivAlong D.frame (adjointConnection D.potential) 2 (selfDualComponent D 2) x
    + covariantDerivAlong D.frame (adjointConnection D.potential) 3 (selfDualComponent D 1) x - cyclicStructureTerm D 0 2 3 x := by
  have hadd : ∀ a b c d f, covariantDerivAlong D.frame (adjointConnection D.potential) a (fun y => D.fieldStrengthComponent b c y + D.fieldStrengthComponent d f y) x =
      covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b c) x + covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent d f) x :=
    fun a b c d f => covariantDerivAlong_add a (hF b c) (hF d f)
  have sw : ∀ a b c, covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent c b) x = -covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b c) x :=
    fun a b c => covariantDerivAlong_fieldStrength_swap hbr a b c x
  have dg : ∀ a b, covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b b) x = 0 := fun a b => covariantDerivAlong_fieldStrength_self hbr a b x
  simp only [divergenceFieldStrength, Fin.sum_univ_four, selfDualComponent_zero_eq, selfDualComponent_one_eq, selfDualComponent_two_eq, hadd, dg]
  rw [← covariantDerivAlong_fieldStrength_cyclic_sum_eq hBi hD hx 0 2 3, sw _ 1 2, sw _ 0 3]
  abel

theorem divergenceFieldStrength_two_eq : divergenceFieldStrength D 2 x = covariantDerivAlong D.frame (adjointConnection D.potential) 0 (selfDualComponent D 1) x + covariantDerivAlong D.frame (adjointConnection D.potential) 1 (selfDualComponent D 2) x
    - covariantDerivAlong D.frame (adjointConnection D.potential) 3 (selfDualComponent D 0) x - cyclicStructureTerm D 0 3 1 x := by
  have hadd : ∀ a b c d f, covariantDerivAlong D.frame (adjointConnection D.potential) a (fun y => D.fieldStrengthComponent b c y + D.fieldStrengthComponent d f y) x =
      covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b c) x + covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent d f) x :=
    fun a b c d f => covariantDerivAlong_add a (hF b c) (hF d f)
  have sw : ∀ a b c, covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent c b) x = -covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b c) x :=
    fun a b c => covariantDerivAlong_fieldStrength_swap hbr a b c x
  have dg : ∀ a b, covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b b) x = 0 := fun a b => covariantDerivAlong_fieldStrength_self hbr a b x
  simp only [divergenceFieldStrength, Fin.sum_univ_four, selfDualComponent_zero_eq, selfDualComponent_one_eq, selfDualComponent_two_eq, hadd, dg]
  rw [← covariantDerivAlong_fieldStrength_cyclic_sum_eq hBi hD hx 0 3 1, sw _ 2 3, sw _ 0 1]
  abel

theorem divergenceFieldStrength_three_eq : divergenceFieldStrength D 3 x = covariantDerivAlong D.frame (adjointConnection D.potential) 0 (selfDualComponent D 2) x - covariantDerivAlong D.frame (adjointConnection D.potential) 1 (selfDualComponent D 1) x
    + covariantDerivAlong D.frame (adjointConnection D.potential) 2 (selfDualComponent D 0) x - cyclicStructureTerm D 0 1 2 x := by
  have hadd : ∀ a b c d f, covariantDerivAlong D.frame (adjointConnection D.potential) a (fun y => D.fieldStrengthComponent b c y + D.fieldStrengthComponent d f y) x =
      covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b c) x + covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent d f) x :=
    fun a b c d f => covariantDerivAlong_add a (hF b c) (hF d f)
  have sw : ∀ a b c, covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent c b) x = -covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b c) x :=
    fun a b c => covariantDerivAlong_fieldStrength_swap hbr a b c x
  have dg : ∀ a b, covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent b b) x = 0 := fun a b => covariantDerivAlong_fieldStrength_self hbr a b x
  simp only [divergenceFieldStrength, Fin.sum_univ_four, selfDualComponent_zero_eq, selfDualComponent_one_eq, selfDualComponent_two_eq, hadd, dg]
  rw [← covariantDerivAlong_fieldStrength_cyclic_sum_eq hBi hD hx 0 1 2, sw _ 3 1, sw _ 0 2]
  abel
end
end FieldStrengthDivergence
end MonopoleEquations
