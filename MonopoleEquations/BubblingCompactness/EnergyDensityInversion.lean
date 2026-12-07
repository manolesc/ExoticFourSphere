import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.BubblingCompactness.InversionPullbackConformality
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.BubblingCompactness.FieldStrengthPullbackNaturality
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyDensity
variable {r s : ℕ}

theorem sum_factorNormSq (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ∑ f, factorNormSq f w = ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [factorNormSq, factorInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_ite_eq]
  simp [sq]

theorem contDiff_fieldStrength_flat (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fieldStrength Frame.flat A) :=
  contDiffOn_univ.1 ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature (Frame.isSmoothOn_flat isOpen_univ) hA.contDiffOn).2.1

theorem fieldStrength_flat_antisymm (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength Frame.flat A x j i = -fieldStrength Frame.flat A x i j :=
  ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature (Frame.isSmoothOn_flat isOpen_univ) hA.contDiffOn).2.2.2.1 x i j

theorem norm_fieldStrength_sq_eq (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) (x : RealFourSpace) :
    ‖fieldStrength Frame.flat A x‖ ^ 2 = ‖selfDualFieldStrength Frame.flat A x‖ ^ 2 + ‖antiSelfDualFieldStrength Frame.flat A x‖ ^ 2 :=
  ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew _ (fun i j => fieldStrength_flat_antisymm A hA x i j)).2.1

theorem continuous_selfDualFieldStrength_flat (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) : Continuous (selfDualFieldStrength Frame.flat A) :=
  show Continuous fun x => selfDualComponents _ (fieldStrength Frame.flat A x) from
    (selfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp (contDiff_fieldStrength_flat A hA).continuous

theorem contDiff_antiSelfDualFieldStrength_flat (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (antiSelfDualFieldStrength Frame.flat A) :=
  show ContDiff ℝ ∞ fun x => antiSelfDualComponents _ (fieldStrength Frame.flat A x) from
    (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff.comp (contDiff_fieldStrength_flat A hA)

variable (v : TwoChartConnection r s)

theorem quaternionNegInv_involutive_norm_contDiffOn : (∀ y : RealFourSpace, quaternionNegInv (quaternionNegInv y) = y ∧ ‖quaternionNegInv y‖ = ‖y‖⁻¹) ∧
    ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ :=
  ⟨((Fact.out : NegInvPullbackIsConformal) 0 0 0 univ isOpen_univ contDiffOn_const).1.2,
    ((Fact.out : NegInvPullbackIsConformal) 0 0 0 univ isOpen_univ contDiffOn_const).1.1⟩

theorem quaternionNegInv_ne_zero {w : RealFourSpace} (hw : w ≠ 0) : quaternionNegInv w ≠ 0 := by
  intro h0
  have := ((quaternionNegInv_involutive_norm_contDiffOn).1 w).2
  rw [h0, norm_zero] at this
  exact hw (norm_eq_zero.1 (inv_eq_zero.1 this.symm))

theorem contDiffOn_pullbackPotentialAtInfinity (h : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) {0}ᶜ := by
  have := ((Fact.out : NegInvPullbackIsConformal) r s v.potentialAtInfinity univ isOpen_univ h.contDiff_potentialAtInfinity.contDiffOn).2.1
  rw [Set.compl_eq_univ_sdiff]; simpa using this

theorem isTransition_clutchingMap (h : v.IsSmoothAntiSelfDual) :
    IsTransition Frame.flat {0}ᶜ Frame.flat {0}ᶜ id (fun x => ((1 : ℍ), (1 : ℍ), v.clutchingMap x)) :=
  ((Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition (Frame.isSmoothOn_flat isOpen_compl_singleton) h.isClutchingMap.1
    (fun y hy => h.isClutchingMap.2 y hy)).1

theorem potential_eq_transitionPotential (h : v.IsSmoothAntiSelfDual) : ∀ x ∈ ({0}ᶜ : Set RealFourSpace), v.potential x = transitionPotential Frame.flat id
    (fun x => ((1 : ℍ), (1 : ℍ), v.clutchingMap x)) (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) x := by
  intro x hx
  rw [((Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition (Frame.isSmoothOn_flat isOpen_compl_singleton) h.isClutchingMap.1
    (fun y hy => h.isClutchingMap.2 y hy)).2]
  exact h.potential_eq_gaugeTransform_pullback_of_ne_zero x hx

theorem norm_fieldStrength_halves_eq_pullback (h : v.IsSmoothAntiSelfDual) (y : RealFourSpace) (hy : y ≠ 0) :
    ‖selfDualFieldStrength Frame.flat v.potential y‖ = ‖selfDualFieldStrength Frame.flat (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y‖ ∧
    ‖antiSelfDualFieldStrength Frame.flat v.potential y‖ = ‖antiSelfDualFieldStrength Frame.flat (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y‖ := by
  have := (Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (isTransition_clutchingMap v h) (contDiffOn_pullbackPotentialAtInfinity v h) (potential_eq_transitionPotential v h) y hy
  exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.1⟩

theorem sq_norm_fieldStrength_halves_eq_inversion_div (h : v.IsSmoothAntiSelfDual) (y : RealFourSpace) (hy : y ≠ 0) :
    ‖selfDualFieldStrength Frame.flat v.potential y‖ ^ 2 = ‖selfDualFieldStrength Frame.flat v.potentialAtInfinity (quaternionNegInv y)‖ ^ 2 / ‖y‖ ^ 8 ∧
    ‖antiSelfDualFieldStrength Frame.flat v.potential y‖ ^ 2 = ‖antiSelfDualFieldStrength Frame.flat v.potentialAtInfinity (quaternionNegInv y)‖ ^ 2 / ‖y‖ ^ 8 := by
  have hinv := ((Fact.out : NegInvPullbackIsConformal) r s v.potentialAtInfinity univ isOpen_univ h.contDiff_potentialAtInfinity.contDiffOn).2.2.1 y
    (by simpa using hy)
  obtain ⟨h1, h2⟩ := norm_fieldStrength_halves_eq_pullback v h y hy
  refine ⟨?_, ?_⟩
  · rw [h1, ← sum_factorNormSq, ← sum_factorNormSq, Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => (hinv f).1
  · rw [h2, ← sum_factorNormSq, ← sum_factorNormSq, Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => (hinv f).2.1

theorem selfDualFieldStrength_potentialAtInfinity_eq_zero (h : v.IsSmoothAntiSelfDual) (w : RealFourSpace) : selfDualFieldStrength Frame.flat v.potentialAtInfinity w = 0 := by
  have key : Set.EqOn (selfDualFieldStrength Frame.flat v.potentialAtInfinity) (fun _ => 0) {0}ᶜ := by
    intro w hw
    have hw' : w ≠ 0 := hw
    set y := quaternionNegInv w with hydef
    have hy : y ≠ 0 := quaternionNegInv_ne_zero hw'
    have hqy : quaternionNegInv y = w := ((quaternionNegInv_involutive_norm_contDiffOn).1 w).1
    have e := (sq_norm_fieldStrength_halves_eq_inversion_div v h y hy).1
    rw [h.selfDualFieldStrength_eq_zero y, norm_zero, hqy] at e
    have hy8 : ‖y‖ ^ 8 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy)
    have : ‖selfDualFieldStrength Frame.flat v.potentialAtInfinity w‖ ^ 2 = 0 := by
      field_simp at e
      nlinarith [sq_nonneg ‖selfDualFieldStrength Frame.flat v.potentialAtInfinity w‖]
    simpa using this
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0) (continuous_selfDualFieldStrength_flat _ h.contDiff_potentialAtInfinity) continuous_const key) w

theorem energyDensity_eq_antiSelfDualEnergyDensity_inversion_div (h : v.IsSmoothAntiSelfDual) (y : RealFourSpace) (hy : y ≠ 0) :
    v.energyDensity y = antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity (quaternionNegInv y) / ‖y‖ ^ 8 :=
  (sq_norm_fieldStrength_halves_eq_inversion_div v h y hy).2

theorem sq_norm_fieldStrength_eq_energyDensity (h : v.IsSmoothAntiSelfDual) (y : RealFourSpace) : ‖fieldStrength Frame.flat v.potential y‖ ^ 2 = v.energyDensity y := by
  rw [norm_fieldStrength_sq_eq _ h.contDiff_potential, h.selfDualFieldStrength_eq_zero y, norm_zero]
  simp [TwoChartConnection.energyDensity, antiSelfDualEnergyDensity]

theorem sq_norm_fieldStrength_potentialAtInfinity (h : v.IsSmoothAntiSelfDual) (w : RealFourSpace) : ‖fieldStrength Frame.flat v.potentialAtInfinity w‖ ^ 2 = antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity w := by
  rw [norm_fieldStrength_sq_eq _ h.contDiff_potentialAtInfinity, selfDualFieldStrength_potentialAtInfinity_eq_zero v h w, norm_zero]
  simp [antiSelfDualEnergyDensity]

theorem contDiff_energyDensity (h : v.IsSmoothAntiSelfDual) : ContDiff ℝ ∞ v.energyDensity :=
  show ContDiff ℝ ∞ fun y => ‖antiSelfDualFieldStrength Frame.flat v.potential y‖ ^ 2 from
    (contDiff_norm_sq ℝ).comp (contDiff_antiSelfDualFieldStrength_flat _ h.contDiff_potential)

theorem energyDensity_nonneg (y : RealFourSpace) : 0 ≤ v.energyDensity y := sq_nonneg _

end EnergyDensity
end MonopoleEquations
