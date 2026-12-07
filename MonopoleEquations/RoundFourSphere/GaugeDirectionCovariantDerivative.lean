import MonopoleEquations.RoundFourSphere.ChiralGaugeActions
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryGaugeActionCalculus
variable {r s : ℕ}

theorem quaternionCoords_neg (p : ℍ) (j : Fin 4) : quaternionCoords (-p) j = -quaternionCoords p j := by
  fin_cases j <;> simp [quaternionCoords]
theorem toQuaternion_ne_zero {y : RealFourSpace} (hy : y ≠ 0) : toQuaternion y ≠ 0 := by
  intro h; apply hy; rw [← norm_eq_zero, ← norm_toQuaternion, h, norm_zero]
theorem normSq_toQuaternion (y : RealFourSpace) : Quaternion.normSq (toQuaternion y) = ‖y‖ ^ 2 := by
  rw [Quaternion.normSq_eq_norm_mul_self, norm_toQuaternion]; ring
theorem toQuaternion_re (y : RealFourSpace) : (toQuaternion y).re = y 0 := by simp [toQuaternion]
theorem quaternionNegInv_apply_zero (y : RealFourSpace) : quaternionNegInv y 0 = -((Quaternion.normSq (toQuaternion y))⁻¹ * y 0) := by
  have : quaternionNegInv y 0 = quaternionCoords (-(toQuaternion y)⁻¹) 0 := rfl
  rw [this, quaternionCoords_neg, Quaternion.inv_def, quaternionCoords_smul]
  simp [quaternionCoords, toQuaternion]

theorem quaternion_star_smul (c : ℝ) (p : ℍ) : star (c • p) = c • star p := by ext <;> simp

theorem sum_frameChange_mul_leftRightMulMatrix_quaternionNegInv {y : RealFourSpace} (hy : y ≠ 0) (g : RealFourSpace → GaugeAmbientAlgebra r s) (m n : Fin 4) :
    ∑ j, (‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition g) y) (EuclideanSpace.single m 1) j * leftRightMulMatrix (toQuaternion (quaternionNegInv y)) 1 j n =
      -(‖y‖⁻¹ ^ 3 * leftRightMulMatrix 1 (‖y‖⁻¹ • star (toQuaternion y)) m n) := by
  have hS : Quaternion.normSq (toQuaternion y) ≠ 0 := Quaternion.normSq_ne_zero.2 (toQuaternion_ne_zero hy)
  have key : ∀ j, (‖y‖⁻¹ ^ 2 • SpinGaugeMonoid.frameChange (clutchingTransition g) y) (EuclideanSpace.single m 1) j *
      leftRightMulMatrix (toQuaternion (quaternionNegInv y)) 1 j n = (-(‖y‖⁻¹ ^ 4 * (Quaternion.normSq (toQuaternion y))⁻¹)) *
        (quaternionCoords (star (toQuaternion y) * quaternionBasis m * star (toQuaternion y)) j * quaternionCoords (star (toQuaternion y) * quaternionBasis n) j) := by
    intro j
    rw [ContinuousLinearMap.smul_apply, PiLp.smul_apply, SpinGaugeMonoid.frameChange, leftRightMulCLM_single, toQuaternion_quaternionNegInv]
    simp only [clutchingTransition, leftRightMulMatrix, Quaternion.inv_def, quaternion_star_smul, star_star, star_one, mul_one,
      star_trivial, smul_mul_assoc, mul_smul_comm, neg_mul, quaternionCoords_smul, quaternionCoords_neg, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, sum_quaternionCoords_mul_eq_normSq_mul]
  simp only [leftRightMulMatrix, one_mul, quaternion_star_smul, star_star, star_trivial, mul_smul_comm, quaternionCoords_smul]
  field_simp

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem codiffSelfDualOperator_sub {e : Frame} {Γ : Connection W} {a b : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) : codiffSelfDualOperator e Γ (a - b) x = codiffSelfDualOperator e Γ a x - codiffSelfDualOperator e Γ b x := by
  simp only [codiffSelfDualOperator, covariantFirstOrderOperator, ← Finset.sum_sub_distrib, ← map_sub]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (covariantDerivAlong_sub ha hb i)
theorem covariantDeriv_add {e : Frame} {Γ : Connection W} {u v : RealFourSpace → W} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) : covariantDeriv e Γ (u + v) x = covariantDeriv e Γ u x + covariantDeriv e Γ v x := by
  ext i; simp only [covariantDeriv, PiLp.add_apply]; exact covariantDerivAlong_add hu hv i
end

theorem contDiff_adjointConnection {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (adjointConnection A) :=
  contDiff_pi.mpr fun i => (InfinitesimalGaugeAlgebra.bracket (r := r) (s := s)).contDiff.comp
    ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp hA)
theorem contDiff_covariantDeriv {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) {u : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (covariantDeriv Frame.flat (adjointConnection A) u) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_covariantDeriv (Frame.isSmoothOn_flat isOpen_univ) (contDiff_adjointConnection hA).contDiffOn hu.contDiffOn

theorem codiffSelfDualOperator_covariantDeriv_snd_eq_zero {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (hasd : ∀ y, selfDualFieldStrength Frame.flat A y = 0)
    {u : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hu : ContDiff ℝ ∞ u) (x : RealFourSpace) :
    (codiffSelfDualOperator Frame.flat (adjointConnection A) (covariantDeriv Frame.flat (adjointConnection A) u) x).snd = 0 := by
  have he := Frame.isSmoothOn_flat isOpen_univ
  rw [((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize _ _ _ x).2.1]
  have hR : ∀ i j, iteratedCovariantDerivTwo Frame.flat (adjointConnection A) u x i j - iteratedCovariantDerivTwo Frame.flat (adjointConnection A) u x j i =
      InfinitesimalGaugeAlgebra.bracket (fieldStrength Frame.flat A x i j) (u x) := by
    intro i j
    rw [(Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature he (contDiff_adjointConnection hA).contDiffOn hu.contDiffOn x (mem_univ _) i j,
      ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA.contDiffOn).2.2.1 x (mem_univ _) i j]
  have hF := hasd x
  have hc : covariantDeriv Frame.flat ((adjointConnection A).cotangentTensor Frame.flat) (covariantDeriv Frame.flat (adjointConnection A) u) x =
    iteratedCovariantDerivTwo Frame.flat (adjointConnection A) u x := rfl
  rw [hc]
  refine PiLp.ext fun a => ?_
  have hFa := congrArg (fun z : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => z a) hF
  fin_cases a <;> simp [selfDualFieldStrength, selfDualComponents, antisymmetrize, cotangentTensorEntry] at hFa ⊢ <;>
    rw [hR, hR, ← ContinuousLinearMap.add_apply, ← map_add, hFa] <;> simp

theorem cotangentAdjointRepresentation_negativeAction_apply [Fact CotangentAdjointRepresentationProperties] (k : SpinGaugeMonoid r s) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (m : Fin 4) :
    (cotangentAdjointRepresentation r s).negativeAction k a m = ∑ n, leftRightMulMatrix 1 k.2.1 m n • InfinitesimalGaugeAlgebra.adjointAction k.2.2 (a n) := by
  have h := (Fact.out : CotangentAdjointRepresentationProperties) r s
  rw [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, h.2.1]
  simp only [h.2.2.1]
theorem cotangentAdjointRepresentation_positiveAction_apply [Fact CotangentAdjointRepresentationProperties] (k : SpinGaugeMonoid r s) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (m : Fin 4) :
    (cotangentAdjointRepresentation r s).positiveAction k a m = ∑ n, leftRightMulMatrix 1 k.1 m n • InfinitesimalGaugeAlgebra.adjointAction k.2.2 (a n) := by
  have h := (Fact.out : CotangentAdjointRepresentationProperties) r s
  rw [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, h.2.1]
  simp only [h.2.2.1]

end UnitaryGaugeActionCalculus
end MonopoleEquations
