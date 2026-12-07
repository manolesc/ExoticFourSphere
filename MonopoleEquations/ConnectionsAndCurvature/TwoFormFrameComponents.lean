import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace RadialHomotopyIntegral
variable {W A : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

def twoFormFrameComponents (e : Frame) (β : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W) (y : RealFourSpace) : CotangentTensor (CotangentTensor W) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => β y (e.basisVector i y) (e.basisVector j y)

@[simp] theorem frameComponents_apply (α : RealFourSpace → RealFourSpace →L[ℝ] W) (y : RealFourSpace) (i : Fin 4) :
    frameComponents e α y i = α y (e.basisVector i y) := rfl
@[simp] theorem twoFormFrameComponents_apply (β : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W) (y : RealFourSpace) (i j : Fin 4) :
    twoFormFrameComponents e β y i j = β y (e.basisVector i y) (e.basisVector j y) := rfl

theorem apply_eq_zero_of_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) {M : RealFourSpace →L[ℝ] A}
    (h : ∀ i, M (e.basisVector i x) = 0) (u : RealFourSpace) : M u = 0 := by
  rw [← he.frame_apply_coframe hx u, Frame.apply_eq_sum_basisVector, map_sum]
  simp [h]

theorem contDiffOn_frameComponents (he : e.IsSmoothOn U) {α : RealFourSpace → RealFourSpace →L[ℝ] W} (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (frameComponents e α) U :=
  contDiffOn_toLp fun j => hα.clm_apply (he.contDiffOn_basisVector j)

theorem contDiffOn_twoFormFrameComponents (he : e.IsSmoothOn U) {β : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W}
    (hβ : ContDiffOn ℝ ∞ β U) : ContDiffOn ℝ ∞ (twoFormFrameComponents e β) U :=
  contDiffOn_toLp fun i => contDiffOn_toLp fun j => (hβ.clm_apply (he.contDiffOn_basisVector i)).clm_apply (he.contDiffOn_basisVector j)

theorem antisymmetrize_covariantDeriv_frameComponents (he : e.IsSmoothOn U) {α : RealFourSpace → RealFourSpace →L[ℝ] W} (hα : ContDiffOn ℝ ∞ α U)
    (hx : x ∈ U) (i j : Fin 4) :
    antisymmetrize W (covariantDeriv e (Connection.cotangentTensor 0 e) (frameComponents e α) x) i j =
      fderiv ℝ α x (e.basisVector i x) (e.basisVector j x) - fderiv ℝ α x (e.basisVector j x) (e.basisVector i x) := by
  have hd : DifferentiableAt ℝ (frameComponents e α) x := he.differentiableAt (contDiffOn_frameComponents he hα) hx
  have hαd : DifferentiableAt ℝ α x := he.differentiableAt hα hx
  have hv : ∀ k, DifferentiableAt ℝ (e.basisVector k) x := fun k => he.differentiableAt (he.contDiffOn_basisVector k) hx
  rw [antisymmetrize_apply, covariantDeriv_apply, covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hd, covariantDerivAlong_cotangentTensor_apply hd]
  simp only [covariantDerivAlong, frameComponents_apply, Pi.zero_apply, zero_apply, add_zero]
  rw [Frame.directionalDeriv_clm_apply hαd (hv j), Frame.directionalDeriv_clm_apply hαd (hv i)]
  have hb := he.vectorFieldBracket_basisVector hx i j
  rw [VectorField.lieBracket_eq] at hb
  have key : α x (e.directionalDeriv i (e.basisVector j) x) - α x (e.directionalDeriv j (e.basisVector i) x) =
      ∑ k, e.connectionCoeff i j k x • α x (e.basisVector k x) - ∑ k, e.connectionCoeff j i k x • α x (e.basisVector k x) := by
    rw [← map_sub, ← Finset.sum_sub_distrib]
    simp only [Frame.directionalDeriv, hb, map_sum, map_smul, ← sub_smul, Frame.connectionCoeff_sub_swap]
  simp only [Frame.directionalDeriv] at key ⊢
  linear_combination (norm := module) key

theorem covariantDeriv_twoFormFrameComponents (he : e.IsSmoothOn U) {β : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W} (hβ : ContDiffOn ℝ ∞ β U)
    (hx : x ∈ U) (i j k : Fin 4) :
    covariantDeriv e ((Connection.cotangentTensor (0 : Connection W) e).cotangentTensor e) (twoFormFrameComponents e β) x i j k =
      fderiv ℝ β x (e.basisVector i x) (e.basisVector j x) (e.basisVector k x) + β x (e.directionalDeriv i (e.basisVector j) x) (e.basisVector k x) +
        β x (e.basisVector j x) (e.directionalDeriv i (e.basisVector k) x) - ∑ m, e.connectionCoeff i k m x • β x (e.basisVector j x) (e.basisVector m x) -
        ∑ m, e.connectionCoeff i j m x • β x (e.basisVector m x) (e.basisVector k x) := by
  have hd : DifferentiableAt ℝ (twoFormFrameComponents e β) x := he.differentiableAt (contDiffOn_twoFormFrameComponents he hβ) hx
  have hd1 : DifferentiableAt ℝ (fun y => twoFormFrameComponents e β y j) x :=
    he.differentiableAt ((contDiffOn_piLp_iff (W := CotangentTensor W)).mp (contDiffOn_twoFormFrameComponents he hβ) j) hx
  have hβd : DifferentiableAt ℝ β x := he.differentiableAt hβ hx
  have hv : ∀ k, DifferentiableAt ℝ (e.basisVector k) x := fun k => he.differentiableAt (he.contDiffOn_basisVector k) hx
  have hβj : DifferentiableAt ℝ (fun y => β y (e.basisVector j y)) x := hβd.clm_apply (hv j)
  rw [covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hd]
  show (covariantDerivAlong e (Connection.cotangentTensor (0 : Connection W) e) i (fun y => twoFormFrameComponents e β y j) x - ∑ m, e.connectionCoeff i j m x • twoFormFrameComponents e β x m) k = _
  rw [PiLp.sub_apply, covariantDerivAlong_cotangentTensor_apply hd1]
  simp only [covariantDerivAlong, twoFormFrameComponents_apply, Pi.zero_apply, zero_apply, add_zero]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, twoFormFrameComponents_apply]
  rw [Frame.directionalDeriv_clm_apply hβj (hv k), Frame.directionalDeriv_clm_apply hβd (hv j)]
  simp only [Frame.directionalDeriv, add_apply]

theorem cyclic_sum_covariantDeriv_twoFormFrameComponents (he : e.IsSmoothOn U) {β : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W}
    (hβ : ContDiffOn ℝ ∞ β U) (hx : x ∈ U) (hs : ∀ v w, β x v w = -β x w v) (i j k : Fin 4) :
    covariantDeriv e ((Connection.cotangentTensor (0 : Connection W) e).cotangentTensor e) (twoFormFrameComponents e β) x i j k +
      covariantDeriv e ((Connection.cotangentTensor (0 : Connection W) e).cotangentTensor e) (twoFormFrameComponents e β) x j k i +
      covariantDeriv e ((Connection.cotangentTensor (0 : Connection W) e).cotangentTensor e) (twoFormFrameComponents e β) x k i j =
    fderiv ℝ β x (e.basisVector i x) (e.basisVector j x) (e.basisVector k x) +
      fderiv ℝ β x (e.basisVector j x) (e.basisVector k x) (e.basisVector i x) +
      fderiv ℝ β x (e.basisVector k x) (e.basisVector i x) (e.basisVector j x) := by
  have P : ∀ i j k, β x (e.directionalDeriv i (e.basisVector j) x) (e.basisVector k x) + β x (e.basisVector k x) (e.directionalDeriv j (e.basisVector i) x) -
      ∑ m, e.connectionCoeff i j m x • β x (e.basisVector m x) (e.basisVector k x) -
      ∑ m, e.connectionCoeff j i m x • β x (e.basisVector k x) (e.basisVector m x) = 0 := by
    intro i j k
    have hb := he.vectorFieldBracket_basisVector hx i j
    rw [VectorField.lieBracket_eq] at hb
    have hs' : ∑ m, e.connectionCoeff j i m x • β x (e.basisVector k x) (e.basisVector m x) =
        -∑ m, e.connectionCoeff j i m x • β x (e.basisVector m x) (e.basisVector k x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [hs (e.basisVector k x) (e.basisVector m x), smul_neg]
    rw [hs (e.basisVector k x) (e.directionalDeriv j (e.basisVector i) x), hs']
    have h2 : β x (e.directionalDeriv i (e.basisVector j) x) (e.basisVector k x) - β x (e.directionalDeriv j (e.basisVector i) x) (e.basisVector k x) =
        ∑ m, e.structureCoeff i j m x • β x (e.basisVector m x) (e.basisVector k x) := by
      rw [← sub_apply, ← map_sub]
      simp only [Frame.directionalDeriv, hb, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply]
    have h3 : ∑ m, e.structureCoeff i j m x • β x (e.basisVector m x) (e.basisVector k x) =
        ∑ m, e.connectionCoeff i j m x • β x (e.basisVector m x) (e.basisVector k x) -
          ∑ m, e.connectionCoeff j i m x • β x (e.basisVector m x) (e.basisVector k x) := by
      rw [← Finset.sum_sub_distrib]
      simp only [← sub_smul, Frame.connectionCoeff_sub_swap]
    linear_combination (norm := module) h2 + h3
  rw [covariantDeriv_twoFormFrameComponents he hβ hx, covariantDeriv_twoFormFrameComponents he hβ hx, covariantDeriv_twoFormFrameComponents he hβ hx]
  linear_combination (norm := module) P i j k + P j k i + P k i j

end RadialHomotopyIntegral
end MonopoleEquations
