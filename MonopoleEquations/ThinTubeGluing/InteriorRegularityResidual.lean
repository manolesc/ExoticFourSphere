import MonopoleEquations.ThinTubeGluing.InteriorRegularitySupportBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InteriorRegularityInduction

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

def residual (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W')
    (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b' : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W) (x : RealFourSpace) : W' :=
  symbolFrameOperator e γ b f x - firstOrderOp a b' f x

def commutatorScalarMul (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (β : RealFourSpace → ℝ) (y : RealFourSpace) : W →L[ℝ] W' :=
  ∑ i, (fderiv ℝ β y (e.basisVector i y)) • γ i

def negDifferentialTensor (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (β : RealFourSpace → ℝ) (y : RealFourSpace) :
    W →L[ℝ] (RealFourSpace →L[ℝ] W) :=
  -(ContinuousLinearMap.smulRightL ℝ RealFourSpace W (fderiv ℝ β y))

variable {U : Set RealFourSpace} {e : Frame} {γ : Fin 4 → W →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'}

theorem contDiffOn_commutatorScalarMul (he : ContDiffOn ℝ ∞ e U) {β : RealFourSpace → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ContDiffOn ℝ ∞ (commutatorScalarMul e γ β) U :=
  ContDiffOn.sum fun i _ => (FirstOrderOperatorEstimate.contDiffOn_fderiv_apply_basisVector hβ he i).smul contDiffOn_const

theorem contDiff_negDifferentialTensor {β : RealFourSpace → ℝ} (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (negDifferentialTensor W β) :=
  ((ContinuousLinearMap.smulRightL ℝ RealFourSpace W).contDiff.comp
    (hβ.fderiv_right FirstOrderOperatorEstimate.infty_add_one_le)).neg

theorem contDiffOn_symbolFrameOperator (hU : IsOpen U) (he : ContDiffOn ℝ ∞ e U) (hb : ContDiffOn ℝ ∞ b U)
    {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (symbolFrameOperator e γ b f) U := by
  show ContDiffOn ℝ ∞ (fun x => ∑ i, γ i (fderiv ℝ f x (e.basisVector i x)) + b x (f x)) U
  refine ContDiffOn.add (ContDiffOn.sum fun i _ => ?_) (hb.clm_apply hf)
  exact (γ i).contDiff.comp_contDiffOn
    ((JetNormCalculus.contDiffOn_fderiv_of_isOpen hU hf).clm_apply (FirstOrderOperatorEstimate.contDiffOn_basisVector he i))

theorem contDiffOn_firstOrderOp (hU : IsOpen U) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b' : RealFourSpace → W →L[ℝ] W'}
    (ha : ContDiffOn ℝ ∞ a U) (hb' : ContDiffOn ℝ ∞ b' U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (firstOrderOp a b' f) U :=
  (ha.clm_apply (JetNormCalculus.contDiffOn_fderiv_of_isOpen hU hf)).add (hb'.clm_apply hf)

theorem contDiffOn_residual (hU : IsOpen U) (he : ContDiffOn ℝ ∞ e U) (hb : ContDiffOn ℝ ∞ b U)
    {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b' : RealFourSpace → W →L[ℝ] W'}
    (ha : ContDiffOn ℝ ∞ a U) (hb' : ContDiffOn ℝ ∞ b' U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (residual e γ b a b' f) U :=
  (contDiffOn_symbolFrameOperator hU he hb hf).sub (contDiffOn_firstOrderOp hU ha hb' hf)

theorem sum_directionalDeriv_smul_add_eq (hU : IsOpen U) {β : RealFourSpace → ℝ} (hβ : ContDiff ℝ ∞ β) {f : RealFourSpace → W}
    (hf : ContDiffOn ℝ ∞ f U) (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b' : RealFourSpace → W →L[ℝ] W') {y : RealFourSpace}
    (hy : y ∈ U) :
    ∑ i, γ i (e.directionalDeriv i (fun z => β z • f z) y) + b y (β y • f y) =
      a y (fderiv ℝ (fun z => β z • f z) y) + (β y • residual e γ b a b' f y + commutatorScalarMul e γ β y (f y) +
        a y (negDifferentialTensor W β y (f y)) + b' y (β y • f y)) := by
  have hfd : DifferentiableAt ℝ f y :=
    (hf.differentiableOn FirstOrderOperatorEstimate.infty_ne_zero).differentiableAt (hU.mem_nhds hy)
  have hβd : DifferentiableAt ℝ β y := hβ.differentiable FirstOrderOperatorEstimate.infty_ne_zero y
  have hd : fderiv ℝ (fun z => β z • f z) y =
      β y • fderiv ℝ f y + (fderiv ℝ β y).smulRight (f y) := fderiv_smul hβd hfd
  simp [Frame.directionalDeriv, hd, residual, symbolFrameOperator, firstOrderOp, commutatorScalarMul, negDifferentialTensor, Finset.smul_sum, Finset.sum_add_distrib, smul_sub,
    smul_add]
  abel

end InteriorRegularityInduction
end MonopoleEquations
