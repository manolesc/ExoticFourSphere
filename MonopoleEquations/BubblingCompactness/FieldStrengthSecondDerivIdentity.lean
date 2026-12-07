import MonopoleEquations.BubblingCompactness.FieldStrengthDivergenceComponents
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDivergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def curvatureIdentityRhs (D : LocalConfiguration r s V) (j k : Fin 4) (x : RealFourSpace) : InfinitesimalGaugeAlgebra r s :=
  covariantDerivAlong D.frame (adjointConnection D.potential) j (divergenceFieldStrength D k) x - covariantDerivAlong D.frame (adjointConnection D.potential) k (divergenceFieldStrength D j) x +
    ∑ i, (InfinitesimalGaugeAlgebra.bracket (D.fieldStrengthComponent i j x) (D.fieldStrengthComponent i k x) - InfinitesimalGaugeAlgebra.bracket (D.fieldStrengthComponent i k x) (D.fieldStrengthComponent i j x) +
      ∑ m, (D.frame.structureCoeff i j m x • covariantDerivAlong D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i k) x -
        D.frame.structureCoeff i k m x • covariantDerivAlong D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i j) x) +
      covariantDerivAlong D.frame (adjointConnection D.potential) i (cyclicStructureTerm D i j k) x)

variable {D : LocalConfiguration r s V}

theorem covariantDerivAlong_divergenceFieldStrength {x : RealFourSpace} (j k : Fin 4)
    (hc : ∀ i, DifferentiableAt ℝ (covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent i k)) x) :
    covariantDerivAlong D.frame (adjointConnection D.potential) j (divergenceFieldStrength D k) x =
      ∑ i, covariantDerivAlong D.frame (adjointConnection D.potential) j (covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent i k)) x :=
  covariantDerivAlong_sum j Finset.univ (fun i => covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent i k)) (fun i _ => hc i)

theorem sumCovariantDerivSq_fieldStrength_eq (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ) (hBi : FieldStrengthCyclicIdentity) (hD : D.IsSmooth)
    {x : RealFourSpace} (hx : x ∈ D.domain)
    (hc : ∀ a i j, ContDiffOn ℝ ∞ (covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent i j)) D.domain)
    (hB : ∀ i j k, ContDiffOn ℝ ∞ (cyclicStructureTerm D i j k) D.domain)
    (hcomm : ∀ i j a b, covariantDerivAlong D.frame (adjointConnection D.potential) i (covariantDerivAlong D.frame (adjointConnection D.potential) j (D.fieldStrengthComponent a b)) x =
      covariantDerivAlong D.frame (adjointConnection D.potential) j (covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent a b)) x + InfinitesimalGaugeAlgebra.bracket (D.fieldStrengthComponent i j x) (D.fieldStrengthComponent a b x)
        + ∑ m, D.frame.structureCoeff i j m x • covariantDerivAlong D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent a b) x) (j k : Fin 4) :
    sumCovariantDerivSq D.frame (adjointConnection D.potential) (D.fieldStrengthComponent j k) x = curvatureIdentityRhs D j k x := by
  have hU := hD.frame_isSmoothOn.isOpen
  have dc : ∀ a i j, DifferentiableAt ℝ (covariantDerivAlong D.frame (adjointConnection D.potential) a (D.fieldStrengthComponent i j)) x :=
    fun a i j => differentiableAt_of_contDiffOn_of_isOpen hU (hc a i j) hx
  have step2 : ∀ i, covariantDerivAlong D.frame (adjointConnection D.potential) i (covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent j k)) x =
      covariantDerivAlong D.frame (adjointConnection D.potential) i (covariantDerivAlong D.frame (adjointConnection D.potential) j (D.fieldStrengthComponent i k)) x -
      covariantDerivAlong D.frame (adjointConnection D.potential) i (covariantDerivAlong D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j)) x +
      covariantDerivAlong D.frame (adjointConnection D.potential) i (cyclicStructureTerm D i j k) x := by
    intro i
    have ev : covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent j k) =ᶠ[𝓝 x] fun y =>
        covariantDerivAlong D.frame (adjointConnection D.potential) j (D.fieldStrengthComponent i k) y - covariantDerivAlong D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) y + cyclicStructureTerm D i j k y :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => covariantDerivAlong_fieldStrength_eq_sub_add hbr hBi hD hy i j k
    rw [covariantDerivAlong_congr i ev, covariantDerivAlong_add (f := fun y => covariantDerivAlong D.frame (adjointConnection D.potential) j (D.fieldStrengthComponent i k) y -
      covariantDerivAlong D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) y) (g := cyclicStructureTerm D i j k) i ((dc j i k).sub (dc k i j))
      (differentiableAt_of_contDiffOn_of_isOpen hU (hB i j k) hx),
      covariantDerivAlong_sub i (dc j i k) (dc k i j)]
  have e1 : ∀ i, covariantDerivAlong D.frame (adjointConnection D.potential) i (covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent j k)) x =
      (covariantDerivAlong D.frame (adjointConnection D.potential) j (covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent i k)) x -
        covariantDerivAlong D.frame (adjointConnection D.potential) k (covariantDerivAlong D.frame (adjointConnection D.potential) i (D.fieldStrengthComponent i j)) x) +
      (InfinitesimalGaugeAlgebra.bracket (D.fieldStrengthComponent i j x) (D.fieldStrengthComponent i k x) - InfinitesimalGaugeAlgebra.bracket (D.fieldStrengthComponent i k x) (D.fieldStrengthComponent i j x) +
        ∑ m, (D.frame.structureCoeff i j m x • covariantDerivAlong D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i k) x -
          D.frame.structureCoeff i k m x • covariantDerivAlong D.frame (adjointConnection D.potential) m (D.fieldStrengthComponent i j) x) +
        covariantDerivAlong D.frame (adjointConnection D.potential) i (cyclicStructureTerm D i j k) x) := by
    intro i
    rw [step2, hcomm i j i k, hcomm i k i j, Finset.sum_sub_distrib]
    abel
  simp only [sumCovariantDerivSq, curvatureIdentityRhs]
  rw [covariantDerivAlong_divergenceFieldStrength j k (fun i => dc i i k), covariantDerivAlong_divergenceFieldStrength k j (fun i => dc i i j),
    Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib, Finset.sum_sub_distrib]
end FieldStrengthDivergence
end MonopoleEquations
