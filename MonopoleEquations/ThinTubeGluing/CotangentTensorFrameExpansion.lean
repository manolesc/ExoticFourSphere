import MonopoleEquations.ThinTubeGluing.CoframeExpansionOfDerivative
open scoped Topology RealInnerProductSpace ContDiff ENNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.CovariantJetNormEstimates

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem contDiffOn_covariantDeriv {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ : Connection W}
    (hΓ : ContDiffOn ℝ ∞ Γ U) {ξ : RealFourSpace → W} (hξ : ContDiffOn ℝ ∞ ξ U) :
    ContDiffOn ℝ ∞ (covariantDeriv e Γ ξ) U := by
  have hD : ContDiffOn ℝ ∞ (fun y => fderiv ℝ ξ y) U := hξ.fderiv_of_isOpen he.isOpen (by simp)
  have hc : ContDiffOn ℝ ∞ (fun y => fun i : Fin 4 => covariantDerivAlong e Γ i ξ y) U := by
    refine contDiffOn_pi.2 fun i => ?_
    exact (hD.clm_apply (he.contDiffOn.clm_apply contDiffOn_const)).add
      ((contDiffOn_pi.1 hΓ i).clm_apply hξ)
  have := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => W)).symm.contDiff.comp_contDiffOn hc
  exact this

def toCotangentTensor (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : (RealFourSpace →L[ℝ] W) →L[ℝ] CotangentTensor W :=
  piLpCLM fun j => ContinuousLinearMap.apply ℝ W (EuclideanSpace.single j 1)

def ofCotangentTensor (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : CotangentTensor W →L[ℝ] (RealFourSpace →L[ℝ] W) :=
  ∑ j, ContinuousLinearMap.smulRightL ℝ RealFourSpace W (EuclideanSpace.proj j) ∘L piLpProj W j

theorem ofCotangentTensor_toCotangentTensor (L : RealFourSpace →L[ℝ] W) : ofCotangentTensor W (toCotangentTensor W L) = L := by
  ext v
  conv_rhs => rw [← sum_smul_single_eq v]
  simp [ofCotangentTensor, toCotangentTensor, map_sum, map_smul]

def frameDerivExpansion (e : Frame) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (y : RealFourSpace) :
    CotangentTensor W →L[ℝ] (RealFourSpace →L[ℝ] W) :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ RealFourSpace W (EuclideanSpace.proj i ∘L e.coframe y) ∘L piLpProj W i

def frameConnectionExpansion (e : Frame) (Γ : Connection W) (y : RealFourSpace) : W →L[ℝ] (RealFourSpace →L[ℝ] W) :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ RealFourSpace W (EuclideanSpace.proj i ∘L e.coframe y) ∘L Γ y i

theorem contDiffOn_smulRightL_proj_comp_coframe {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.smulRightL ℝ RealFourSpace W (EuclideanSpace.proj i ∘L e.coframe y)) U :=
  (ContinuousLinearMap.smulRightL ℝ RealFourSpace W).contDiff.comp_contDiffOn
    (contDiffOn_const.clm_comp (contDiffOn_coframe he))

theorem contDiffOn_frameDerivExpansion {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ (frameDerivExpansion e W) U := by
  have : frameDerivExpansion e W = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ RealFourSpace W (EuclideanSpace.proj i ∘L e.coframe y) ∘L piLpProj W i := rfl
  rw [this]
  exact ContDiffOn.sum fun i _ => (contDiffOn_smulRightL_proj_comp_coframe he i).clm_comp contDiffOn_const

theorem contDiffOn_frameConnectionExpansion {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ : Connection W}
    (hΓ : ContDiffOn ℝ ∞ Γ U) : ContDiffOn ℝ ∞ (frameConnectionExpansion e Γ) U := by
  have : frameConnectionExpansion e Γ = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ RealFourSpace W (EuclideanSpace.proj i ∘L e.coframe y) ∘L Γ y i := rfl
  rw [this]
  exact ContDiffOn.sum fun i _ => (contDiffOn_smulRightL_proj_comp_coframe he i).clm_comp (contDiffOn_pi.1 hΓ i)

theorem fderiv_eq_frameDerivExpansion_sub_frameConnectionExpansion {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {y : RealFourSpace} (hy : y ∈ U) (Γ : Connection W)
    (ξ : RealFourSpace → W) : fderiv ℝ ξ y = frameDerivExpansion e W y (covariantDeriv e Γ ξ y) - frameConnectionExpansion e Γ y (ξ y) := by
  ext v
  rw [fderiv_eq_sum_coframe_smul_directionalDeriv he hy]
  simp [frameDerivExpansion, frameConnectionExpansion, covariantDeriv, covariantDerivAlong, Frame.coframe, ← Finset.sum_sub_distrib, smul_add]

end MonopoleEquations.CovariantJetNormEstimates
