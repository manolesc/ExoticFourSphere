import MonopoleEquations.ConnectionsAndCurvature.ChartPullbackExtension
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CoordinateFormTransfer
open _root_.MonopoleEquations.Frame

variable {e e' : Frame} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace →L[ℝ] RealFourSpace} {x : RealFourSpace}

theorem fderiv_basisVector_eq_sum (hI : fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O) (i : Fin 4) :
    fderiv ℝ ψ x (e.basisVector i x) = ∑ j, O (EuclideanSpace.single i 1) j • e'.basisVector j (ψ x) := by
  have h := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (EuclideanSpace.single i 1)) hI
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at h
  rw [Frame.basisVector, h, apply_eq_sum_basisVector]

theorem pullbackOneForm_basisVector (hI : fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O) (m : OneFormSpace) (i : Fin 4) :
    pullbackOneForm (fderiv ℝ ψ x) m (e.basisVector i x) = ∑ j, O (EuclideanSpace.single i 1) j * m (e'.basisVector j (ψ x)) := by
  simp [fderiv_basisVector_eq_sum hI, map_sum, map_smul]

theorem pullbackTwoForm_basisVector (hI : fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O) (m : BilinearFormSpace) (i j : Fin 4) :
    pullbackTwoForm (fderiv ℝ ψ x) m (e.basisVector i x) (e.basisVector j x) = ∑ k, O (EuclideanSpace.single i 1) k *
      ∑ l, O (EuclideanSpace.single j 1) l * m (e'.basisVector k (ψ x)) (e'.basisVector l (ψ x)) := by
  simp [fderiv_basisVector_eq_sum hI, map_sum, map_smul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem cotangentTensorMap_one_apply (w : CotangentTensor ℝ) (i : Fin 4) :
    pullbackTensorMap O (1 : ℝ →L[ℝ] ℝ) w i = ∑ j, O (EuclideanSpace.single i 1) j * w j := by
  simp [pullbackTensorMap]

theorem cotangentTensorMap_cotangentTensorMap_one_apply (w : CotangentTensor (CotangentTensor ℝ)) (i j : Fin 4) :
    pullbackTensorMap O (pullbackTensorMap O (1 : ℝ →L[ℝ] ℝ)) w i j =
      ∑ k, O (EuclideanSpace.single i 1) k * ∑ l, O (EuclideanSpace.single j 1) l * w k l := by
  simp [pullbackTensorMap, Finset.mul_sum]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)

theorem oneFormInCoords_eq_pullbackOneForm_of_isSection {α : 𝒜.LocalFamily (CotangentTensor ℝ)} (hα : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSection α) {a c : Fin 𝒜.numCharts}
    {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a c) :
    oneFormInCoords (G.frame a) (α a) x = pullbackOneForm (fderiv ℝ (𝒜.transition a c) x) (oneFormInCoords (G.frame c) (α c) (𝒜.transition a c x)) := by
  have hI := (G.frame_isLocalIsometry a c).fderiv_comp_frame_eq x hx
  have hy : 𝒜.transition a c x ∈ 𝒜.chartTarget c := (G.frame_isLocalIsometry a c).mapsTo hx
  refine oneForm_ext_of_basisVector (G.frame_isSmoothOn a) hx.1 fun i => ?_
  rw [oneFormInCoords_basisVector (G.frame_isSmoothOn a) hx.1, pullbackOneForm_basisVector hI]
  simp only [oneFormInCoords_basisVector (G.frame_isSmoothOn c) hy]
  have h := hα a c x hx
  rw [h]; exact cotangentTensorMap_one_apply _ i

theorem isSection_frameComponents_of_eq_pullbackOneForm {A : 𝒜.LocalFamily OneFormSpace}
    (hA : ∀ a c, ∀ x ∈ 𝒜.overlap a c, A a x = pullbackOneForm (fderiv ℝ (𝒜.transition a c) x) (A c (𝒜.transition a c x))) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSection (fun a => frameComponents (G.frame a) (A a)) := by
  intro a c x hx
  have hI := (G.frame_isLocalIsometry a c).fderiv_comp_frame_eq x hx
  ext i
  show A a x (G.frame a |>.basisVector i x) = pullbackTensorMap (G.transitionRotation a c x) (1 : ℝ →L[ℝ] ℝ) (frameComponents (G.frame c) (A c) _) i
  rw [cotangentTensorMap_one_apply, hA a c x hx, pullbackOneForm_basisVector hI]; rfl

theorem twoFormInCoords_eq_pullbackTwoForm_of_isSection {f : 𝒜.LocalFamily (CotangentTensor (CotangentTensor ℝ))} (hf : (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).cotangentTensor G).IsSection f)
    {a c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a c) :
    twoFormInCoords (G.frame a) (f a) x = pullbackTwoForm (fderiv ℝ (𝒜.transition a c) x) (twoFormInCoords (G.frame c) (f c) (𝒜.transition a c x)) := by
  have hI := (G.frame_isLocalIsometry a c).fderiv_comp_frame_eq x hx
  have hy : 𝒜.transition a c x ∈ 𝒜.chartTarget c := (G.frame_isLocalIsometry a c).mapsTo hx
  refine bilinearForm_ext_of_basisVector (G.frame_isSmoothOn a) hx.1 fun i j => ?_
  rw [twoFormInCoords_basisVector (G.frame_isSmoothOn a) hx.1, pullbackTwoForm_basisVector hI]
  simp only [twoFormInCoords_basisVector (G.frame_isSmoothOn c) hy]
  have h := hf a c x hx
  rw [h]; exact cotangentTensorMap_cotangentTensorMap_one_apply _ i j

theorem isSection_twoFormFrameComponents_of_eq_pullbackTwoForm {B : 𝒜.LocalFamily BilinearFormSpace}
    (hB : ∀ a c, ∀ x ∈ 𝒜.overlap a c, B a x = pullbackTwoForm (fderiv ℝ (𝒜.transition a c) x) (B c (𝒜.transition a c x))) :
    (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).cotangentTensor G).IsSection (fun a => twoFormFrameComponents (G.frame a) (B a)) := by
  intro a c x hx
  have hI := (G.frame_isLocalIsometry a c).fderiv_comp_frame_eq x hx
  ext i j
  show B a x (G.frame a |>.basisVector i x) (G.frame a |>.basisVector j x) =
    pullbackTensorMap (G.transitionRotation a c x) (pullbackTensorMap (G.transitionRotation a c x) (1 : ℝ →L[ℝ] ℝ)) (twoFormFrameComponents (G.frame c) (B c) _) i j
  rw [cotangentTensorMap_cotangentTensorMap_one_apply, hB a c x hx, pullbackTwoForm_basisVector hI]; rfl

end

end CoordinateFormTransfer
end MonopoleEquations
