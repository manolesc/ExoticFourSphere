import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugeGluing

variable {r s : ℕ}

theorem starModule_real_quaternion : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩
attribute [local instance] starModule_real_quaternion

theorem flat_directionalDeriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (i : Fin 4) (f : RealFourSpace → W)
    (x : RealFourSpace) : Frame.flat.directionalDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem gaugeTransform_congr {U : Set RealFourSpace} (hU : IsOpen U) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (h : EqOn g g' U)
    (A : GaugePotential r s) : EqOn (gaugeTransform Frame.flat g A) (gaugeTransform Frame.flat g' A) U := by
  intro x hx
  have hev : g =ᶠ[𝓝 x] g' := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  simp only [gaugeTransform, Frame.directionalDeriv, hev.fderiv_eq, h hx]

theorem norm_cotangentTensor_le_two_mul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : CotangentTensor W) {B : ℝ}
    (h : ∀ i, ‖v i‖ ≤ B) : ‖v‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  rw [PiLp.norm_eq_of_L2]
  rw [show 2 * B = Real.sqrt ((2 * B) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_four]
  have := fun i => pow_le_pow_left₀ (norm_nonneg (v i)) (h i) 2
  nlinarith [this 0, this 1, this 2, this 3]

theorem norm_cotangentTensor_apply_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : CotangentTensor W)
    (i : Fin 4) : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i

theorem opNorm_le_four_mul_of_basis {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : RealFourSpace →L[ℝ] W) {B : ℝ}
    (h : ∀ i, ‖L (EuclideanSpace.single i 1)‖ ≤ B) : ‖L‖ ≤ 4 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have hv : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using this
  have hvi : ∀ i, ‖v i‖ ≤ ‖v‖ := fun i => PiLp.norm_apply_le v i
  calc ‖L v‖ = ‖∑ i, v i • L (EuclideanSpace.single i 1)‖ := by
        conv_lhs => rw [← hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ i, ‖v i • L (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖v‖ * B := by
        apply Finset.sum_le_sum; intro i _
        rw [norm_smul]
        exact mul_le_mul (hvi i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = 4 * B * ‖v‖ := by simp; ring

theorem contDiffOn_star {U : Set RealFourSpace} {G : RealFourSpace → GaugeAmbientAlgebra r s} (h : ContDiffOn ℝ ∞ G U) :
    ContDiffOn ℝ ∞ (fun x => star (G x)) U :=
  (starL' ℝ : GaugeAmbientAlgebra r s ≃L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn h

theorem isSmoothUnitaryOn_mul_star_and_norm_fderiv_le [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] {U : Set RealFourSpace} (hU : IsOpen U) (A : GaugePotential r s)
    (hA : ContDiffOn ℝ ∞ A U) (G₁ G₂ : RealFourSpace → GaugeAmbientAlgebra r s) (h1 : IsSmoothUnitaryOn G₁ U) (h2 : IsSmoothUnitaryOn G₂ U)
    (B : ℝ) (hb1 : ∀ x ∈ U, ‖gaugeTransform Frame.flat G₁ A x‖ ≤ B)
    (hb2 : ∀ x ∈ U, ‖gaugeTransform Frame.flat G₂ A x‖ ≤ B) :
    IsSmoothUnitaryOn (fun x => G₁ x * star (G₂ x)) U ∧ ∀ x ∈ U, ∀ i,
      ‖fderiv ℝ (fun x => G₁ x * star (G₂ x)) x (EuclideanSpace.single i 1)‖ ≤
        2 * ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ * B := by
  have hN := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  have GC := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat U A G₂ (flat_isSmoothOn hU) hA h2
  have hH : IsSmoothUnitaryOn (fun x => G₁ x * star (G₂ x)) U :=
    ⟨h1.contDiffOn.mul (contDiffOn_star h2.contDiffOn), fun x hx => mul_mem (h1.mem_unitary x hx) (Unitary.star_mem (h2.mem_unitary x hx))⟩
  refine ⟨hH, fun x hx i => ?_⟩
  have GC2 := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat U _ _ (flat_isSmoothOn hU) GC.1 hH
  have e1 := GC2.2.2.1 x hx i
  have e2 := GC.2.2.2.1 _ hH hx
  have e3 : EqOn (fun x => G₁ x * star (G₂ x) * G₂ x) G₁ U := fun y hy => by
    simp [mul_assoc, Unitary.star_mul_self_of_mem (h2.mem_unitary y hy)]
  have e4 := gaugeTransform_congr hU e3 A hx
  rw [flat_directionalDeriv] at e1
  rw [e1]
  have hu := hH.mem_unitary x hx
  set Lt := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖
  have k1 : ‖(G₁ x * star (G₂ x)) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform Frame.flat G₂ A x i)‖ ≤ Lt * B := by
    rw [((hN.2.1 _ hu).2.2 _).1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_cotangentTensor_apply_le _ i).trans (hb2 x hx)) (norm_nonneg _))
  have k2 : ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform Frame.flat (fun x => G₁ x * star (G₂ x))
      (gaugeTransform Frame.flat G₂ A) x i) * (G₁ x * star (G₂ x))‖ ≤ Lt * B := by
    rw [((hN.2.1 _ hu).2.2 _).2, e2, e4]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_cotangentTensor_apply_le _ i).trans (hb1 x hx)) (norm_nonneg _))
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ Lt * B + Lt * B := add_le_add k1 k2
    _ = _ := by ring

end AnnulusGaugeGluing
end MonopoleEquations
