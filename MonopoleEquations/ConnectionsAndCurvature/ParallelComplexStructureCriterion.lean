import MonopoleEquations.ConnectionsAndCurvature.SelfDualCurvatureQuaternion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelComplexStructureCurvature

open ConnectionCurvatureIdentities

theorem hasParallelComplexStructureOn_iff_isParallel (e : Frame) (U : Set RealFourSpace) :
    e.HasParallelComplexStructureOn U ↔ IsParallel e U e.torsionFreeMetricConnection e.torsionFreeMetricConnection fun _ => leftRightMulCLM (imaginaryUnits 0) 1 := by
  constructor
  · intro h
    refine ⟨contDiffOn_const, fun x hx i => ?_⟩
    rw [Frame.directionalDeriv_const, zero_add]
    exact (torsionFreeMetricConnection_commute_iff e x i).2 (h x hx i)
  · intro h x hx i
    have := h.frameDeriv_add_comp_eq_comp x hx i
    rw [Frame.directionalDeriv_const, zero_add] at this
    exact (torsionFreeMetricConnection_commute_iff e x i).1 this

theorem curvature_zero (e : Frame) (x : RealFourSpace) (i j : Fin 4) : curvature e (0 : Connection ℝ) x i j = 0 := by
  simp [curvature]

theorem contDiffOn_zero_connection (U : Set RealFourSpace) : ContDiffOn ℝ ∞ (0 : Connection ℝ) U :=
  (contDiff_const (c := (0 : Fin 4 → ℝ →L[ℝ] ℝ))).contDiffOn

theorem secondCovariantDeriv_symm [Fact CurvatureIdentities] {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    iteratedCovariantDerivTwo e (0 : Connection ℝ) f x i j = iteratedCovariantDerivTwo e (0 : Connection ℝ) f x j i := by
  have := (Fact.out : CurvatureIdentities).secondCovariantDeriv_sub_swap_eq_curvature he (contDiffOn_zero_connection U) hf x hx i j
  rw [curvature_zero] at this
  simp only [zero_apply] at this
  exact sub_eq_zero.1 this

theorem selfDualPart_antisymmetrize_covariantDeriv_complexStructure [Fact CurvatureIdentities] [Fact ParallelMapProperties] {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ}
    (he : e.IsSmoothOn U) (hK : e.HasParallelComplexStructureOn U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U)
    (a : Fin 3) : selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => complexStructure (covariantDeriv e (0 : Connection ℝ) f y)) x)) a =
      if a = 0 then divCovariantDeriv e (0 : Connection ℝ) f x else 0 := by
  have hpar := (hasParallelComplexStructureOn_iff_isParallel e U).1 hK
  have hu : ContDiffOn ℝ ∞ (covariantDeriv e (0 : Connection ℝ) f) U := contDiffOn_covariantDeriv he (contDiffOn_zero_connection U) hf
  have hcov : ∀ i, covariantDerivAlong e e.torsionFreeMetricConnection i (fun y => (fun _ => leftRightMulCLM (imaginaryUnits 0) 1) y (covariantDeriv e (0 : Connection ℝ) f y)) x =
      leftRightMulCLM (imaginaryUnits 0) 1 (covariantDerivAlong e e.torsionFreeMetricConnection i (covariantDeriv e (0 : Connection ℝ) f) x) :=
    fun i => (Fact.out : ParallelMapProperties).covariantDerivAlong_map_eq he.isOpen hpar x hx (he.differentiableAt hu hx) i
  have hB : ∀ i j, covariantDerivAlong e (Connection.cotangentTensor 0 e) i (fun y => complexStructure (covariantDeriv e (0 : Connection ℝ) f y)) x j =
      leftRightMulCLM (imaginaryUnits 0) 1 (iteratedCovariantDerivTwo e (0 : Connection ℝ) f x i) j := fun i j =>
    congrArg (fun v : RealFourSpace => v j) (hcov i)
  have hs := secondCovariantDeriv_symm he hf hx
  have hl : divCovariantDeriv e (0 : Connection ℝ) f x = ∑ i, iteratedCovariantDerivTwo e (0 : Connection ℝ) f x i i := rfl
  fin_cases a <;> simp [selfDualComponents, hB, leftRightMulCLM_imaginaryUnit_apply_zero, leftRightMulCLM_imaginaryUnit_apply_one, leftRightMulCLM_imaginaryUnit_apply_two, leftRightMulCLM_imaginaryUnit_apply_three, hl, Fin.sum_univ_four] <;>
    linarith [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]

end ParallelComplexStructureCurvature
end MonopoleEquations
