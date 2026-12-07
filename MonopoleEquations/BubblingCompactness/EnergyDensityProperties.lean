import MonopoleEquations.BubblingCompactness.EnergyDensityGaugeInvariance

open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set

noncomputable section

namespace MonopoleEquations

namespace EnergyDensity

variable {r s : ℕ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def pointwiseAdjointLinearEquiv (h0 : RealFourSpace → GaugeAmbientAlgebra r s) (hu : ∀ y, h0 y ∈ unitary (GaugeAmbientAlgebra r s)) :
    (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) ≃ₗ[ℝ] (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) where
  toFun α y := pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (h0 y)) (α y)
  invFun β y := pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (star (h0 y))) (β y)
  map_add' a b := by funext y; simp
  map_smul' c a := by funext y; simp
  left_inv α := by
    funext y
    refine PiLp.ext fun i => ?_
    rw [cotangentTensorMap_one_apply, cotangentTensorMap_one_apply, ← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
      Unitary.star_mul_self_of_mem (hu y), InfinitesimalGaugeAlgebra.adjointAction_one]
    rfl
  right_inv β := by
    funext y
    refine PiLp.ext fun i => ?_
    rw [cotangentTensorMap_one_apply, cotangentTensorMap_one_apply, ← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
      Unitary.mul_star_self_of_mem (hu y), InfinitesimalGaugeAlgebra.adjointAction_one]
    rfl

theorem contDiff_potential_and_eq_gaugeTransform_star (v v' : TwoChartConnection r s) (h : v.IsSmoothAntiSelfDual) (h0 : RealFourSpace → GaugeAmbientAlgebra r s) (u0 : IsSmoothUnitaryOn h0 univ)
    (hA : v'.potential = gaugeTransform Frame.flat h0 v.potential) :
    ContDiff ℝ ∞ v'.potential ∧ v.potential = gaugeTransform Frame.flat (fun y => star (h0 y)) v'.potential := by
  have GC := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ v.potential h0 (Frame.isSmoothOn_flat isOpen_univ)
    h.contDiff_potential.contDiffOn u0
  refine ⟨by rw [hA]; exact contDiffOn_univ.1 GC.1, ?_⟩
  funext x
  rw [hA]
  exact (GC.2.2.2.2.1 (mem_univ x)).symm

theorem codiffSelfDualKernelDim_eq_of_gaugeTransform (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (v v' : TwoChartConnection r s) (h : v.IsSmoothAntiSelfDual) (h0 : RealFourSpace → GaugeAmbientAlgebra r s)
    (u0 : IsSmoothUnitaryOn h0 univ) (hA : v'.potential = gaugeTransform Frame.flat h0 v.potential) : v'.codiffSelfDualKernelDim = v.codiffSelfDualKernelDim := by
  obtain ⟨_, hb⟩ := contDiff_potential_and_eq_gaugeTransform_star v v' h h0 u0 hA
  set Φ := pointwiseAdjointLinearEquiv h0 (fun y => u0.mem_unitary y trivial)
  have hK : v'.codiffSelfDualL2Kernel = Φ '' v.codiffSelfDualL2Kernel := by
    ext β
    constructor
    · intro hβ
      exact ⟨Φ.symm β, adjointAction_mem_codiffSelfDualL2Kernel_of_gaugeTransform P hP v' v (fun y => star (h0 y)) (isSmoothUnitaryOn_star u0) hb β hβ,
        Φ.apply_symm_apply β⟩
    · rintro ⟨α, hα, rfl⟩
      exact adjointAction_mem_codiffSelfDualL2Kernel_of_gaugeTransform P hP v v' h0 u0 hA α hα
  unfold TwoChartConnection.codiffSelfDualKernelDim
  rw [hK, ← LinearEquiv.coe_coe, Submodule.span_image, LinearEquiv.finrank_map_eq]

theorem mem_chiralAdjointL2Kernel_iff_of_gaugeTransform (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (v v' : TwoChartConnection r s) (h : v.IsSmoothAntiSelfDual) (h0 : RealFourSpace → GaugeAmbientAlgebra r s)
    (u0 : IsSmoothUnitaryOn h0 univ) (hA : v'.potential = gaugeTransform Frame.flat h0 v.potential) (ψ : RealFourSpace → V) :
    ψ ∈ v.chiralAdjointL2Kernel P ↔ (fun y => P.groupAction (h0 y) (ψ y)) ∈ v'.chiralAdjointL2Kernel P := by
  obtain ⟨hv', hb⟩ := contDiff_potential_and_eq_gaugeTransform_star v v' h h0 u0 hA
  constructor
  · exact groupAction_mem_chiralAdjointL2Kernel_of_gaugeTransform P hP v v' h0 u0 h.contDiff_potential hA ψ
  · intro hψ
    have := groupAction_mem_chiralAdjointL2Kernel_of_gaugeTransform P hP v' v (fun y => star (h0 y)) (isSmoothUnitaryOn_star u0) hv' hb _ hψ
    convert this using 1
    funext y
    rw [← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul,
      Unitary.star_mul_self_of_mem (u0.mem_unitary y trivial), hP.groupAction_one]
    rfl

end EnergyDensity

open EnergyDensity in
theorem energyDensityProperties : EnergyDensityProperties := by
  unfold EnergyDensityProperties ForallRepresentation
  intro r s V _ _ _ P τ hP v h
  exact ⟨exists_energyDensity_le_mul_inv_one_add_sq_norm_pow v h, contDiff_energyDensity v h, energyDensity_nonneg v, sq_norm_fieldStrength_eq_energyDensity v h, selfDualFieldStrength_potentialAtInfinity_eq_zero v h, energyDensity_eq_antiSelfDualEnergyDensity_inversion_div v h, integrable_energyDensity v h,
    integrable_energyDensity_smul v h, integrable_energyDensity_mul_sq_norm v h, energy_eq_zero_iff v h, fieldStrength_potentialAtInfinity_eq_zero_of_energy_eq_zero v h,
    fun h0 h1 u0 u1 => isSmoothAntiSelfDual_gaugeTransform v h h0 h1 u0 u1,
    fun v' h0 _ hI => ⟨energyDensity_eq_of_potential_eq_gaugeTransform v v' h h0 hI.isSmoothUnitaryOn_chartZero hI.potential_eq, codiffSelfDualKernelDim_eq_of_gaugeTransform P hP v v' h h0 hI.isSmoothUnitaryOn_chartZero hI.potential_eq,
      mem_chiralAdjointL2Kernel_iff_of_gaugeTransform P hP v v' h h0 hI.isSmoothUnitaryOn_chartZero hI.potential_eq⟩⟩

instance instFactTwoChartConnectionEnergy : Fact EnergyDensityProperties := ⟨energyDensityProperties⟩

end MonopoleEquations
