import MonopoleEquations.BubblingCompactness.DiagonalConnection
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpRescaling

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem sum_apply_single_mul_apply_single_of_isometry {O N : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (hN : ∀ v, ‖N v‖ = ‖v‖)
    (hON : O ∘L N = 1) (j l : Fin 4) :
    ∑ i, O (EuclideanSpace.single i 1) j * O (EuclideanSpace.single i 1) l =
      if j = l then 1 else 0 := by
  let Oi : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := { toLinearMap := (O : RealFourSpace →ₗ[ℝ] RealFourSpace), norm_map' := hO }
  let Ni : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := { toLinearMap := (N : RealFourSpace →ₗ[ℝ] RealFourSpace), norm_map' := hN }
  have key : ∀ i m, O (EuclideanSpace.single i 1) m = N (EuclideanSpace.single m 1) i := by
    intro i m
    have h1 : O (N (EuclideanSpace.single m 1)) = EuclideanSpace.single m 1 := by
      have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T (EuclideanSpace.single m (1 : ℝ))) hON
      simpa using this
    have h2 := Oi.inner_map_map (N (EuclideanSpace.single m 1)) (EuclideanSpace.single i 1)
    change ⟪O (N (EuclideanSpace.single m 1)), O (EuclideanSpace.single i 1)⟫ = _ at h2
    rw [h1, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h2
    simpa using h2
  simp only [key]
  have h3 := Ni.inner_map_map (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)
  change ⟪N (EuclideanSpace.single j 1), N (EuclideanSpace.single l 1)⟫ = _ at h3
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply, PiLp.inner_apply] at h3
  simp only [map_one, one_mul] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem norm_cotangentTensorMap_of_isometry {O N : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (hN : ∀ v, ‖N v‖ = ‖v‖)
    (hON : O ∘L N = 1) {κ : W →L[ℝ] W'} (hκ : ∀ v, ‖κ v‖ = ‖v‖) (w : CotangentTensor W) :
    ‖pullbackTensorMap O κ w‖ = ‖w‖ := by
  let Ki : W →ₗᵢ[ℝ] W' := { toLinearMap := (κ : W →ₗ[ℝ] W'), norm_map' := hκ }
  have hin : ∀ j l, ⟪κ (w j), κ (w l)⟫ = ⟪w j, w l⟫ := fun j l => Ki.inner_map_map _ _
  have hsq : ‖pullbackTensorMap O κ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [cotangentTensorMap_apply]
    calc ∑ i, ‖∑ j, O (EuclideanSpace.single i 1) j • κ (w j)‖ ^ 2
        = ∑ i, ∑ j, ∑ l, (O (EuclideanSpace.single i 1) j * O (EuclideanSpace.single i 1) l) *
            ⟪w j, w l⟫ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [real_inner_smul_left, real_inner_smul_right, hin]
          ring
      _ = ∑ j, ∑ l, (∑ i, O (EuclideanSpace.single i 1) j * O (EuclideanSpace.single i 1) l) *
            ⟪w j, w l⟫ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ j, ‖w j‖ ^ 2 := by
          simp only [sum_apply_single_mul_apply_single_of_isometry hO hN hON, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, if_true, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
end

section

theorem setIntegral_comp_continuousLinearEquiv (L : RealFourSpace ≃L[ℝ] RealFourSpace) (S : Set RealFourSpace) (g : RealFourSpace → ℝ) :
    (∫ y in L ⁻¹' S, g (L y)) = |(L : RealFourSpace →L[ℝ] RealFourSpace).det|⁻¹ * ∫ y in S, g y := by
  have hdet : LinearMap.det ((L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure RealFourSpace)) hdet
  have h := setIntegral_map_equiv (μ := (volume : Measure RealFourSpace)) L.toHomeomorph.toMeasurableEquiv g S
  have hc : (⇑L.toHomeomorph.toMeasurableEquiv : RealFourSpace → RealFourSpace) = ⇑((L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) := rfl
  rw [hc, hmap, Measure.restrict_smul, integral_smul_measure] at h
  rw [← hc] at h
  change (∫ x in ⇑L.toHomeomorph.toMeasurableEquiv ⁻¹' S, g (L.toHomeomorph.toMeasurableEquiv x)) = _
  rw [← h, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]

theorem integrableOn_comp_continuousLinearEquiv_iff (L : RealFourSpace ≃L[ℝ] RealFourSpace) (S : Set RealFourSpace) (g : RealFourSpace → ℝ) :
    IntegrableOn (fun y => g (L y)) (L ⁻¹' S) ↔ IntegrableOn g S := by
  have hdet : LinearMap.det ((L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure RealFourSpace)) hdet
  have h := integrableOn_map_equiv (μ := (volume : Measure RealFourSpace)) L.toHomeomorph.toMeasurableEquiv
    (f := g) (s := S)
  have hc : (⇑L.toHomeomorph.toMeasurableEquiv : RealFourSpace → RealFourSpace) = ⇑((L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) := rfl
  have hc0 : ENNReal.ofReal |(LinearMap.det ((L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.2 (inv_ne_zero hdet)
  rw [hc, hmap] at h
  have h2 : IntegrableOn g S (ENNReal.ofReal |(LinearMap.det ((L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace))⁻¹| •
      (volume : Measure RealFourSpace)) ↔ IntegrableOn g S := by
    unfold IntegrableOn
    rw [Measure.restrict_smul]
    exact integrable_smul_measure hc0 ENNReal.ofReal_ne_top
  rw [← h2, h]
  rfl
end

end BlowUpRescaling
end MonopoleEquations
