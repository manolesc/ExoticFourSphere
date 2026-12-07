import MonopoleEquations.ProductDecompositionDegree.FactorProjectionEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

section
variable (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary)
include hW hP

theorem fibreAlgebra_mk_parts (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ := hW r s V P hP; exact h g a p m

theorem fibreAlgebra_ext {w w' : FibreAlgebra r s V} (hg : w.gaugePart = w'.gaugePart) (ha : w.adjointPart = w'.adjointPart) (hp : w.positivePart = w'.positivePart) (hm : w.negativePart = w'.negativePart) :
    w = w' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hW r s V P hP
  rw [← h w, ← h w', hg, ha, hp, hm]

theorem fibreAlgebra_add_parts (w w' : FibreAlgebra r s V) : (w + w').gaugePart = w.gaugePart + w'.gaugePart ∧ (w + w').adjointPart = w.adjointPart + w'.adjointPart ∧
    (w + w').positivePart = w.positivePart + w'.positivePart ∧ (w + w').negativePart = w.negativePart + w'.negativePart := by
  obtain ⟨-, -, -, -, ⟨La, ha⟩, ⟨Lp, hp⟩, ⟨Lm, hm⟩, ⟨Lg, hg⟩, -⟩ := hW r s V P hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hg, map_add, hg, hg]
  · rw [← ha, map_add, ha, ha]
  · rw [← hp, map_add, hp, hp]
  · rw [← hm, map_add, hm, hm]

theorem toContinuousLinearMap_columns_of_representation (A : V →L[ℝ] V) : EndColumnSpace.toContinuousLinearMap V (EndColumnSpace.columns V A) = A := (fibreAlgebra_mk_parts hW hP 0 0 A 0).2.2.1
theorem toContinuousLinearMap_columns_of_gaugeAlgebra (A : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) : EndColumnSpace.toContinuousLinearMap (InfinitesimalGaugeAlgebra r s) (EndColumnSpace.columns (InfinitesimalGaugeAlgebra r s) A) = A :=
  (fibreAlgebra_mk_parts hW hP 0 A 0 0).2.1

theorem fibreAlgebraCocycle_eq_conj {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} (B : LiftedPrincipalBundle P 𝒜)
    (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (w : FibreAlgebra r s V) :
    B.fibreAlgebraCocycle a b x w = FibreAlgebra.mk (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * w.gaugePart * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x))
      (B.adjointCocycle a b x * w.adjointPart * B.adjointCocycle b a (𝒜.transition a b x)) (B.positiveActionCocycle a b x * w.positivePart * B.positiveActionCocycle b a (𝒜.transition a b x))
      (B.negativeActionCocycle a b x * w.negativePart * B.negativeActionCocycle b a (𝒜.transition a b x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := fibreAlgebra_mk_parts hW hP (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * w.gaugePart * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x))
      (B.adjointCocycle a b x * w.adjointPart * B.adjointCocycle b a (𝒜.transition a b x)) (B.positiveActionCocycle a b x * w.positivePart * B.positiveActionCocycle b a (𝒜.transition a b x))
      (B.negativeActionCocycle a b x * w.negativePart * B.negativeActionCocycle b a (𝒜.transition a b x))
  refine fibreAlgebra_ext hW hP ?_ ?_ ?_ ?_
  · rw [h1]
    change GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s (((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebraL2 r s)
      (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x))
        (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s w.toFibreAlgebraSum.fst.fst))) = _
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.mulLeftRight_apply]
    rfl
  · rw [h2]
    change EndColumnSpace.toContinuousLinearMap _ (EndColumnSpace.columns _ (B.adjointCocycle a b x * EndColumnSpace.toContinuousLinearMap _ w.toFibreAlgebraSum.fst.snd * B.adjointCocycle b a (𝒜.transition a b x))) = _
    rw [toContinuousLinearMap_columns_of_gaugeAlgebra hW hP]; rfl
  · rw [h3]
    change EndColumnSpace.toContinuousLinearMap _ (EndColumnSpace.columns _ (B.positiveActionCocycle a b x * EndColumnSpace.toContinuousLinearMap _ w.toFibreAlgebraSum.snd.fst * B.positiveActionCocycle b a (𝒜.transition a b x))) = _
    rw [toContinuousLinearMap_columns_of_representation hW hP]; rfl
  · rw [h4]
    change EndColumnSpace.toContinuousLinearMap _ (EndColumnSpace.columns _ (B.negativeActionCocycle a b x * EndColumnSpace.toContinuousLinearMap _ w.toFibreAlgebraSum.snd.snd * B.negativeActionCocycle b a (𝒜.transition a b x))) = _
    rw [toContinuousLinearMap_columns_of_representation hW hP]; rfl
end

end FactorRestrictionExtension
end MonopoleEquations
