import MonopoleEquations.ThinTubeGluing.GaugeTransformExpansionIdentity
open scoped ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GaugeExponentialExpansion

def componentwiseBracket : CotangentTensor GaugeAlgebra →L[ℝ] (GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra) :=
  ∑ i : Fin 4, (ContinuousLinearMap.compL ℝ GaugeAlgebra GaugeAlgebra (CotangentTensor GaugeAlgebra) (inj i)).comp (InfinitesimalGaugeAlgebra.bracket.comp (piLpProj GaugeAlgebra i))

theorem componentwiseBracket_apply (A : CotangentTensor GaugeAlgebra) (ξ : GaugeAlgebra) (j : Fin 4) : componentwiseBracket A ξ j = InfinitesimalGaugeAlgebra.bracket (A j) ξ := by
  simp [componentwiseBracket, inj]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem covariantDeriv_adjointConnection_eq_firstOrderOp (e : Frame) (A : GaugePotential 2 2) (η : RealFourSpace → GaugeAlgebra) (x : RealFourSpace) :
    covariantDeriv e (adjointConnection A) η x = firstOrderOp (fun y => frameComponentMap (e y)) (fun y => componentwiseBracket (A y)) η x := by
  refine PiLp.ext fun j => ?_
  simp [covariantDeriv, covariantDerivAlong, firstOrderOp, adjointConnection, frameComponents_apply, componentwiseBracket_apply, Frame.directionalDeriv, Frame.basisVector]

theorem frameDerivative_eq_firstOrderOp (e : Frame) (η : RealFourSpace → GaugeAlgebra) : frameDerivative e η = firstOrderOp (fun y => frameComponentMap (e y)) (fun _ => 0) η := by
  funext x
  simp [frameDerivative, firstOrderOp]

theorem fderiv_clm_comp_zero_of_fderiv_zero {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : Y →L[ℝ] Z) {F : X → Y}
    (hF : DifferentiableAt ℝ F 0) (hF1 : fderiv ℝ F 0 = 0) : fderiv ℝ (fun w => L (F w)) 0 = 0 := by
  have h := L.hasFDerivAt.comp (0 : X) hF.hasFDerivAt
  rw [show (fun w => L (F w)) = L ∘ F from rfl, h.fderiv, hF1]
  exact L.comp_zero

theorem fderiv_mapComponentwise_comp_zero_of_fderiv_zero {F : GaugeAlgebra → GaugeAlgebra →L[ℝ] GaugeAlgebra} (hF : ContDiff ℝ ∞ F) (hF1 : fderiv ℝ F 0 = 0) :
    fderiv ℝ (fun w => mapComponentwise (F w)) 0 = 0 :=
  fderiv_clm_comp_zero_of_fderiv_zero mapComponentwise ((hF.differentiable (by simp)) 0) hF1

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem integralJetNormSq_add_add_le [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f g h : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (k : ℕ) : integralJetNormSq K k (fun x => f x + g x + h x) ≤ 4 * integralJetNormSq K k f + 4 * integralJetNormSq K k g + 2 * integralJetNormSq K k h := by
  have J := (Fact.out : LocalJetEstimates) W W W K U k hK hU hKU
  have h1 := (J.2.2.2.2 (f + g) h (hf.add hg) hh).2.2.1
  have h2 := (J.2.2.2.2 f g hf hg).2.2.1
  have e : (fun x => f x + g x + h x) = (f + g) + h := rfl
  rw [e]
  linarith

theorem integralJetNormSq_add_le [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f g : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (k : ℕ) : integralJetNormSq K k (fun x => f x + g x) ≤ 2 * integralJetNormSq K k f + 2 * integralJetNormSq K k g :=
  ((Fact.out : LocalJetEstimates) W W W K U k hK hU hKU).2.2.2.2 f g hf hg |>.2.2.1

theorem integralJetNormSq_neg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → W) : integralJetNormSq K k (fun x => -f x) = integralJetNormSq K k f := by
  unfold integralJetNormSq
  congr 1
  funext x
  exact jetNormSq_neg k

end GaugeExponentialExpansion
end MonopoleEquations
