import MonopoleEquations.BubblingCompactness.IteratedCovariantDerivativeAffine
import MonopoleEquations.BubblingCompactness.AffineStructureCoefficients
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem covariantJetBlowUpScaling_holds [Fact CovariantDerivCommutatorIdentities] : CovariantJetBlowUpScaling := by
  intro W _ _ e U Γ u z lam L O he hΓ hu hlam hL hO ψ e' Γ'
  have hcc := ((Fact.out : CovariantDerivCommutatorIdentities) W e U Γ u he hΓ hu).1
  exact ⟨AffineRescalingCovariantDeriv.frame_isSmoothOn_comp_affine he hL hO, fun y hy =>
    ⟨fun k I => AffineRescalingCovariantDeriv.iteratedCovariantDerivAlong_comp_affine he.isOpen hcc hL k I y hy,
     fun k => AffineRescalingCovariantDeriv.iteratedCovariantDerivNormSq_comp_affine he.isOpen hcc hL hlam hO k y hy,
     AffineRescalingCovariantDeriv.sumCovariantDerivSq_comp_affine he.isOpen hcc hL hO y hy,
     fun i j k => AffineRescalingCovariantDeriv.structureCoeff_comp_affine he hL hO hy i j k,
     AffineRescalingCovariantDeriv.volumeDensity_comp_affine hL hO y⟩⟩

instance instFactCovariantJetBlowUpScaling [Fact CovariantDerivCommutatorIdentities] : Fact CovariantJetBlowUpScaling := ⟨covariantJetBlowUpScaling_holds⟩

end MonopoleEquations
