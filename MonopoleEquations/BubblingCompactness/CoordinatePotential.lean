import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeUniformBounds
variable {r s : ℕ}

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem comp_coframe_eq_id {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    e x ∘L e.coframe x = ContinuousLinearMap.id ℝ RealFourSpace :=
  (he.isInvertible x hx).self_comp_inverse

theorem coframe_comp_eq_id {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    e.coframe x ∘L e x = ContinuousLinearMap.id ℝ RealFourSpace :=
  (he.isInvertible x hx).inverse_comp_self

theorem eq_sum_smul_single (w : RealFourSpace) : w = ∑ m, w m • EuclideanSpace.single m (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

theorem continuousLinearMap_apply_eq_sum_smul_single (O : RealFourSpace →L[ℝ] RealFourSpace) (w : RealFourSpace) : O w = ∑ m, w m • O (EuclideanSpace.single m 1) := by
  conv_lhs => rw [eq_sum_smul_single w]
  simp [map_sum, map_smul]

theorem contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U :=
  ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A (flat_isSmoothOn he.isOpen) he contDiffOn_id
    (mapsTo_id U) (fun x hx => by rw [fderiv_id]; change _ = e x ∘L e.coframe x; rw [comp_coframe_eq_id he hx]; rfl) hA).1

theorem fieldStrength_coordinatePotential [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    fieldStrength Frame.flat (coordinatePotential e A) x i j =
      ∑ m, ∑ n, (matrixEntry (e.coframe x) m i * matrixEntry (e.coframe x) n j) • fieldStrength e A x m n :=
  ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A (flat_isSmoothOn he.isOpen) he contDiffOn_id
    (mapsTo_id U) (fun x hx => by rw [fderiv_id]; change _ = e x ∘L e.coframe x; rw [comp_coframe_eq_id he hx]; rfl) hA).2.1 x hx i j

theorem coordinatePotential_apply (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (m : Fin 4) :
    coordinatePotential e A x m = ∑ j, matrixEntry (e.coframe x) j m • A x j := by
  simp [coordinatePotential, pullbackPotential, pullbackTensorMap, matrixEntry]

theorem eq_sum_matrixEntry_smul_coordinatePotential {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    A x = WithLp.toLp 2 fun i => ∑ m, matrixEntry (e x) m i • coordinatePotential e A x m := by
  ext i
  simp only [coordinatePotential_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ m, matrixEntry (e x) m i * matrixEntry (e.coframe x) j m = (EuclideanSpace.single i (1:ℝ)) j := by
    intro j
    have := congrArg (fun w : RealFourSpace => w j) (congrArg (fun O : RealFourSpace →L[ℝ] RealFourSpace => O (EuclideanSpace.single i 1)) (coframe_comp_eq_id he hx))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [← this, continuousLinearMap_apply_eq_sum_smul_single (e.coframe x) (e x _)]
    simp [matrixEntry]
  simp_rw [← Finset.sum_smul, h]
  simp

theorem structureCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have hv : ∀ a : Fin 4, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1:ℝ) := fun _ => rfl
  simp [Frame.structureCoeff, VectorField.lieBracket, hv]

end RadialGaugeUniformBounds
end MonopoleEquations
