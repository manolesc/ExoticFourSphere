import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.BubblingCompactness.InversionPullbackConformality
import MonopoleEquations.BubblingCompactness.FieldStrengthPullbackNaturality
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryGaugeActionCalculus
variable {r s : ℕ}

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ} {ρ : RealFourSpace → W →L[ℝ] W}
theorem isWeightedSection_sub {u u1 u' u1' : RealFourSpace → W} (h : IsWeightedSection n ρ u u1) (h' : IsWeightedSection n ρ u' u1') :
    IsWeightedSection n ρ (u - u') (u1 - u1') :=
  ⟨h.contDiff.sub h'.contDiff, h.contDiff_atInfinity.sub h'.contDiff_atInfinity, fun y hy => by
    simp only [Pi.sub_apply]; rw [h.eq_norm_inv_pow_smul y hy, h'.eq_norm_inv_pow_smul y hy, map_sub, smul_sub]⟩
theorem isWeightedSection_add {u u1 u' u1' : RealFourSpace → W} (h : IsWeightedSection n ρ u u1) (h' : IsWeightedSection n ρ u' u1') :
    IsWeightedSection n ρ (u + u') (u1 + u1') :=
  ⟨h.contDiff.add h'.contDiff, h.contDiff_atInfinity.add h'.contDiff_atInfinity, fun y hy => by
    simp only [Pi.add_apply]; rw [h.eq_norm_inv_pow_smul y hy, h'.eq_norm_inv_pow_smul y hy, map_add, smul_add]⟩
theorem isWeightedSection_neg {u u1 : RealFourSpace → W} (h : IsWeightedSection n ρ u u1) : IsWeightedSection n ρ (-u) (-u1) :=
  ⟨h.contDiff.neg, h.contDiff_atInfinity.neg, fun y hy => by
    simp only [Pi.neg_apply]; rw [h.eq_norm_inv_pow_smul y hy, map_neg, smul_neg]⟩
end

theorem contDiffOn_quaternionNegInv_and_involutive_norm : ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ ∧ ∀ y, quaternionNegInv (quaternionNegInv y) = y ∧ ‖quaternionNegInv y‖ = ‖y‖⁻¹ :=
  ((Fact.out : NegInvPullbackIsConformal) 0 0 (0 : GaugePotential 0 0) univ isOpen_univ contDiffOn_const).1
theorem quaternionNegInv_quaternionNegInv (y : RealFourSpace) : quaternionNegInv (quaternionNegInv y) = y := (contDiffOn_quaternionNegInv_and_involutive_norm.2 y).1
theorem norm_quaternionNegInv (y : RealFourSpace) : ‖quaternionNegInv y‖ = ‖y‖⁻¹ := (contDiffOn_quaternionNegInv_and_involutive_norm.2 y).2
theorem quaternionNegInv_ne_zero {y : RealFourSpace} (hy : y ≠ 0) : quaternionNegInv y ≠ 0 := by
  intro h; have := norm_quaternionNegInv y; rw [h, norm_zero] at this
  exact hy (norm_eq_zero.1 (inv_eq_zero.1 this.symm))
theorem toQuaternion_ofQuaternion (p : ℍ) : toQuaternion (ofQuaternion p) = p := (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion.1 p
theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion.2.2.1 y
theorem toQuaternion_quaternionNegInv (y : RealFourSpace) : toQuaternion (quaternionNegInv y) = -(toQuaternion y)⁻¹ := toQuaternion_ofQuaternion _

theorem norm_adjointAction_of_mem_unitary {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) : ‖InfinitesimalGaugeAlgebra.adjointAction u ξ‖ = ‖ξ‖ :=
  ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ 0 (fun _ => u) (Frame.isSmoothOn_flat isOpen_univ)
    contDiffOn_const ⟨contDiffOn_const, fun _ _ => hu⟩).2.2.2.2.2.1 0 (mem_univ _) ξ
theorem adjointAction_star_adjointAction {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction (star u) (InfinitesimalGaugeAlgebra.adjointAction u ξ) = ξ := by
  have h := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ (fun _ => WithLp.toLp 2 fun _ => ξ) (fun _ => u)
    (Frame.isSmoothOn_flat isOpen_univ) contDiffOn_const ⟨contDiffOn_const, fun _ _ => hu⟩).2.2.2.2.1
    (mem_univ (0 : RealFourSpace))
  have h2 := congrArg (fun z : CotangentTensor (InfinitesimalGaugeAlgebra r s) => z 0) h
  simpa [gaugeTransform, Frame.directionalDeriv] using h2
theorem adjointAction_adjointAction_star {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction u (InfinitesimalGaugeAlgebra.adjointAction (star u) ξ) = ξ := by
  have h := adjointAction_star_adjointAction (Unitary.star_mem hu) ξ
  rwa [star_star] at h
theorem opNorm_adjointAction_le_one {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) : ‖InfinitesimalGaugeAlgebra.adjointAction u‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by rw [norm_adjointAction_of_mem_unitary hu, one_mul]

theorem star_real_smul (c : ℝ) (x : GaugeAmbientAlgebra r s) : star (c • x) = c • star x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · ext <;> simp
  · apply Complex.ext <;> simp
def gaugeAlgebraStarCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s :=
  LinearMap.toContinuousLinearMap ⟨⟨fun x => star x, fun x y => star_add x y⟩, star_real_smul⟩
theorem contDiff_adjointAction : ContDiff ℝ ∞ (fun g : GaugeAmbientAlgebra r s => InfinitesimalGaugeAlgebra.adjointAction g) := by
  have h : (fun g : GaugeAmbientAlgebra r s => InfinitesimalGaugeAlgebra.adjointAction g) = fun g => InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L
      (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) g (gaugeAlgebraStarCLM g) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra) := by
    funext g; rfl
  rw [h]
  exact contDiff_const.clm_comp
    ((((ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s)).contDiff).clm_apply
      (gaugeAlgebraStarCLM (r := r) (s := s)).contDiff).clm_comp contDiff_const)

end UnitaryGaugeActionCalculus
end MonopoleEquations
