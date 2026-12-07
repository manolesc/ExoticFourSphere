import MonopoleEquations.ConnectionsAndCurvature.QuaternionIdentificationFlatSpace
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConstantCurvatureFrames

theorem contDiff_half_one_add_norm_sq : ContDiff ℝ ∞ (fun y : RealFourSpace => (1 + ‖y‖ ^ 2) / 2) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

theorem half_one_add_norm_sq_pos (y : RealFourSpace) : 0 < (1 + ‖y‖ ^ 2) / 2 := by positivity

theorem hasFDerivAt_half_one_add_norm_sq (x : RealFourSpace) :
    HasFDerivAt (fun y : RealFourSpace => (1 + ‖y‖ ^ 2) / 2) (innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : RealFourSpace => 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h := h1.mul_const (1 / 2 : ℝ)
  have hf : (fun y : RealFourSpace => (1 + ‖y‖ ^ 2) / 2) = fun y => (1 + ‖y‖ ^ 2) * (1 / 2) := by
    funext y; ring
  rw [hf]
  refine h.congr_fderiv ?_
  ext v; simp

theorem flat_directionalDeriv_half_one_add_norm_sq (x : RealFourSpace) (i : Fin 4) :
    Frame.flat.directionalDeriv i (fun y : RealFourSpace => (1 + ‖y‖ ^ 2) / 2) x = x i := by
  simp [Frame.directionalDeriv, (hasFDerivAt_half_one_add_norm_sq x).fderiv, Frame.basisVector, Frame.flat, EuclideanSpace.inner_single_right]

theorem covariantDeriv_half_one_add_norm_sq : covariantDeriv Frame.flat (0 : Connection ℝ) (fun y : RealFourSpace => (1 + ‖y‖ ^ 2) / 2) = fun y => y := by
  funext y; ext i; simp [covariantDeriv, covariantDerivAlong, flat_directionalDeriv_half_one_add_norm_sq]

theorem secondCovariantDeriv_half_one_add_norm_sq (x : RealFourSpace) (i l : Fin 4) :
    iteratedCovariantDerivTwo Frame.flat (0 : Connection ℝ) (fun y : RealFourSpace => (1 + ‖y‖ ^ 2) / 2) x i l = if i = l then 1 else 0 := by
  simp only [iteratedCovariantDerivTwo, covariantDeriv_half_one_add_norm_sq]
  have hd : Frame.flat.directionalDeriv i (fun y : RealFourSpace => (y : CotangentTensor ℝ)) x = EuclideanSpace.single i 1 := by
    simp [Frame.directionalDeriv, Frame.basisVector, Frame.flat]
  simp [covariantDeriv, covariantDerivAlong, hd, eq_comm]

theorem stereographicSphere_isSmoothOn [Fact MetricConformalChange] : Frame.stereographicSphere.IsSmoothOn Set.univ :=
  (Fact.out : MetricConformalChange).isSmoothOn_conformalRescale (Frame.isSmoothOn_flat isOpen_univ) contDiff_half_one_add_norm_sq.contDiffOn
    fun y _ => half_one_add_norm_sq_pos y

theorem stereographicSphere_hasConstSectionalCurvature_one [Fact MetricConformalChange] : Frame.stereographicSphere.HasConstSectionalCurvature Set.univ 1 := by
  intro x hx i j k l
  have h := (Fact.out : MetricConformalChange).curvatureTensor_conformalRescale (Frame.isSmoothOn_flat isOpen_univ) contDiff_half_one_add_norm_sq.contDiffOn
    (fun y _ => half_one_add_norm_sq_pos y) x hx i j k l
  rw [show Frame.stereographicSphere = Frame.flat.conformalRescale fun y => (1 + ‖y‖ ^ 2) / 2 from rfl, h]
  simp only [secondCovariantDeriv_half_one_add_norm_sq, covariantDeriv_half_one_add_norm_sq, flat_curvatureTensor_eq_zero, ite_and]
  split_ifs <;> ring

end ConstantCurvatureFrames
end MonopoleEquations
