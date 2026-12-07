import MonopoleEquations.BubblingCompactness.CovariantDerivWeightCalculus
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDivergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D : LocalConfiguration r s V)

def cyclicStructureTerm (i j k : Fin 4) (x : RealFourSpace) : InfinitesimalGaugeAlgebra r s :=
  ∑ m, (D.frame.structureCoeff i j m x • D.fieldStrengthComponent m k x + D.frame.structureCoeff j k m x • D.fieldStrengthComponent m i x + D.frame.structureCoeff k i m x • D.fieldStrengthComponent m j x)

def divergenceFieldStrength (k : Fin 4) (x : RealFourSpace) : InfinitesimalGaugeAlgebra r s := ∑ i, covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent i k) x

def selfDualComponent (a : Fin 3) (x : RealFourSpace) : InfinitesimalGaugeAlgebra r s := selfDualFieldStrength D.frame D.potential x a

theorem selfDualComponent_zero_eq : selfDualComponent D 0 = fun y => D.fieldStrengthComponent 0 1 y + D.fieldStrengthComponent 2 3 y := by
  funext y; simp [selfDualComponent, selfDualFieldStrength, selfDualComponents, cotangentTensorEntry, LocalConfiguration.fieldStrengthComponent]
theorem selfDualComponent_one_eq : selfDualComponent D 1 = fun y => D.fieldStrengthComponent 0 2 y + D.fieldStrengthComponent 3 1 y := by
  funext y; simp [selfDualComponent, selfDualFieldStrength, selfDualComponents, cotangentTensorEntry, LocalConfiguration.fieldStrengthComponent]
theorem selfDualComponent_two_eq : selfDualComponent D 2 = fun y => D.fieldStrengthComponent 0 3 y + D.fieldStrengthComponent 1 2 y := by
  funext y; simp [selfDualComponent, selfDualFieldStrength, selfDualComponents, cotangentTensorEntry, LocalConfiguration.fieldStrengthComponent]

theorem eq_zero_of_eq_neg {v : InfinitesimalGaugeAlgebra r s} (h : v = -v) : v = 0 := by
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

variable {D}
theorem localConfiguration_fieldStrength_swap (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ) (i j : Fin 4) :
    D.fieldStrengthComponent j i = fun y => -D.fieldStrengthComponent i j y := by
  funext y; simp only [LocalConfiguration.fieldStrengthComponent]; exact fieldStrength_apply_swap hbr _ _ _ _ _

theorem covariantDerivAlong_fieldStrength_swap (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ) (a i j : Fin 4) (x : RealFourSpace) :
    covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent j i) x = -covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent i j) x := by
  rw [localConfiguration_fieldStrength_swap hbr i j, covariantDerivAlong_neg]

theorem covariantDerivAlong_fieldStrength_self (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ) (a i : Fin 4) (x : RealFourSpace) :
    covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent i i) x = 0 := by
  have h : D.fieldStrengthComponent i i = fun _ => 0 := by
    funext y
    have := fieldStrength_apply_swap hbr D.frame D.potential y i i
    simp only [LocalConfiguration.fieldStrengthComponent]
    exact eq_zero_of_eq_neg this
  rw [h, covariantDerivAlong_zero]

theorem covariantDerivAlong_fieldStrength_cyclic_sum_eq (hBi : FieldStrengthCyclicIdentity) (hD : D.IsSmooth) {x : RealFourSpace} (hx : x ∈ D.domain) (i j k : Fin 4) :
    covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent j k) x + covariantDerivAlong D.frame (adjointConnection D.potential) j (D.fieldStrengthComponent k i) x +
      covariantDerivAlong D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x = cyclicStructureTerm D i j k x :=
  hBi r s D.frame D.domain D.potential hD.frame_isSmoothOn hD.potential_contDiffOn x hx i j k

theorem covariantDerivAlong_fieldStrength_eq_sub_add (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ) (hBi : FieldStrengthCyclicIdentity) (hD : D.IsSmooth)
    {x : RealFourSpace} (hx : x ∈ D.domain) (i j k : Fin 4) :
    covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent j k) x = covariantDerivAlong D.frame (adjointConnection D.potential) j (D.fieldStrengthComponent i k) x -
      covariantDerivAlong D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x + cyclicStructureTerm D i j k x := by
  rw [← covariantDerivAlong_fieldStrength_cyclic_sum_eq hBi hD hx i j k, covariantDerivAlong_fieldStrength_swap hbr j i k]
  abel
end FieldStrengthDivergence
end MonopoleEquations
