import MonopoleEquations.ConnectionsAndCurvature.CoordinateFormPullback
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CoordinateFormTransfer
open _root_.MonopoleEquations.Frame

def cyclicPermute (T : TrilinearFormSpace) : TrilinearFormSpace :=
  (((ContinuousLinearMap.flipₗᵢ ℝ RealFourSpace RealFourSpace ℝ).toContinuousLinearEquiv : BilinearFormSpace →L[ℝ] BilinearFormSpace) ∘L T).flip

@[simp] theorem cyclicPermute_apply (T : TrilinearFormSpace) (u v w : RealFourSpace) : cyclicPermute T u v w = T v w u := rfl

def extDerivOneForm (A : RealFourSpace → OneFormSpace) (x : RealFourSpace) : BilinearFormSpace := fderiv ℝ A x - (fderiv ℝ A x).flip
def extDerivTwoForm (B : RealFourSpace → BilinearFormSpace) (x : RealFourSpace) : TrilinearFormSpace := fderiv ℝ B x + cyclicPermute (fderiv ℝ B x) + cyclicPermute (cyclicPermute (fderiv ℝ B x))

theorem extDerivOneForm_apply (A : RealFourSpace → OneFormSpace) (x v w : RealFourSpace) :
    extDerivOneForm A x v w = fderiv ℝ A x v w - fderiv ℝ A x w v := rfl
theorem extDerivTwoForm_apply (B : RealFourSpace → BilinearFormSpace) (x u v w : RealFourSpace) :
    extDerivTwoForm B x u v w = fderiv ℝ B x u v w + fderiv ℝ B x v w u + fderiv ℝ B x w u v := rfl

theorem antisymmetrize_apply (w : CotangentTensor (CotangentTensor ℝ)) (i j : Fin 4) : antisymmetrize ℝ w i j = w i j - w j i := by
  simp [antisymmetrize, cotangentTensorEntry]

variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem cotangentTensor_zero_apply (x : RealFourSpace) (i j : Fin 4) (w : CotangentTensor ℝ) :
    Connection.cotangentTensor (0 : Connection ℝ) e x i w j = -∑ k, e.connectionCoeff i j k x * w k := by
  simp [Connection.cotangentTensor]

theorem cotangentTensor_cotangentTensor_zero_apply (x : RealFourSpace) (i j k : Fin 4) (w : CotangentTensor (CotangentTensor ℝ)) :
    (Connection.cotangentTensor (0 : Connection ℝ) e).cotangentTensor e x i w j k =
      -∑ m, e.connectionCoeff i k m x * w j m - ∑ m, e.connectionCoeff i j m x * w m k := by
  simp [Connection.cotangentTensor]

theorem covariantDeriv_cotangentTensor_zero_apply (he : e.IsSmoothOn U) {A : RealFourSpace → OneFormSpace} (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U)
    (i j : Fin 4) : covariantDeriv e (Connection.cotangentTensor 0 e) (frameComponents e A) x i j =
      fderiv ℝ A x (e.basisVector i x) (e.basisVector j x) + A x (e.directionalDeriv i (e.basisVector j) x) -
        ∑ k, e.connectionCoeff i j k x * A x (e.basisVector k x) := by
  have hAd : DifferentiableAt ℝ A x := he.differentiableAt hA hx
  have hv : ∀ k, DifferentiableAt ℝ (e.basisVector k) x := fun k => he.differentiableAt (he.contDiffOn_basisVector k) hx
  have hF : DifferentiableAt ℝ (frameComponents e A) x := he.differentiableAt (contDiffOn_frameComponents he hA) hx
  show (e.directionalDeriv i (frameComponents e A) x + Connection.cotangentTensor 0 e x i (frameComponents e A x)) j = _
  rw [PiLp.add_apply, directionalDeriv_piLp_apply hF, cotangentTensor_zero_apply]
  have h1 : (fun y => frameComponents e A y j) = fun y => A y (e.basisVector j y) := rfl
  rw [h1, directionalDeriv_clm_apply hAd (hv j)]
  simp only [frameComponents, Frame.directionalDeriv]
  ring

theorem directionalDeriv_basisVector_sub (he : e.IsSmoothOn U) (hx : x ∈ U) (i j : Fin 4) :
    e.directionalDeriv i (e.basisVector j) x - e.directionalDeriv j (e.basisVector i) x = ∑ k, e.structureCoeff i j k x • e.basisVector k x := by
  rw [← he.vectorFieldBracket_basisVector hx]; rfl

theorem antisymmetrize_covariantDeriv_frameComponents (he : e.IsSmoothOn U) {A : RealFourSpace → OneFormSpace} (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U)
    (i j : Fin 4) : antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (frameComponents e A) x) i j =
      extDerivOneForm A x (e.basisVector i x) (e.basisVector j x) := by
  rw [antisymmetrize_apply, covariantDeriv_cotangentTensor_zero_apply he hA hx, covariantDeriv_cotangentTensor_zero_apply he hA hx, extDerivOneForm_apply]
  have h1 : A x (e.directionalDeriv i (e.basisVector j) x) - A x (e.directionalDeriv j (e.basisVector i) x) =
      ∑ k, e.structureCoeff i j k x * A x (e.basisVector k x) := by
    rw [← map_sub, directionalDeriv_basisVector_sub he hx]; simp
  have h2 : ∑ k, e.connectionCoeff i j k x * A x (e.basisVector k x) - ∑ k, e.connectionCoeff j i k x * A x (e.basisVector k x) =
      ∑ k, e.structureCoeff i j k x * A x (e.basisVector k x) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← connectionCoeff_sub_swap]; ring
  linear_combination h1 - h2

theorem covariantDeriv_twoFormFrameComponents_apply (he : e.IsSmoothOn U) {B : RealFourSpace → BilinearFormSpace} (hB : ContDiffOn ℝ ∞ B U) (hx : x ∈ U)
    (i j k : Fin 4) : covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (twoFormFrameComponents e B) x i j k =
      fderiv ℝ B x (e.basisVector i x) (e.basisVector j x) (e.basisVector k x) + B x (e.directionalDeriv i (e.basisVector j) x) (e.basisVector k x) +
        B x (e.basisVector j x) (e.directionalDeriv i (e.basisVector k) x) - ∑ m, e.connectionCoeff i k m x * B x (e.basisVector j x) (e.basisVector m x) -
        ∑ m, e.connectionCoeff i j m x * B x (e.basisVector m x) (e.basisVector k x) := by
  have hBd : DifferentiableAt ℝ B x := he.differentiableAt hB hx
  have hv : ∀ k, DifferentiableAt ℝ (e.basisVector k) x := fun k => he.differentiableAt (he.contDiffOn_basisVector k) hx
  have hF : DifferentiableAt ℝ (twoFormFrameComponents e B) x := he.differentiableAt (contDiffOn_twoFormFrameComponents he hB) hx
  have hBj : DifferentiableAt ℝ (fun y => B y (e.basisVector j y)) x := hBd.clm_apply (hv j)
  have hFj : DifferentiableAt ℝ (fun y => twoFormFrameComponents e B y j) x := (piLpProj (CotangentTensor ℝ) j).differentiableAt.comp x hF
  show (e.directionalDeriv i (twoFormFrameComponents e B) x + (Connection.cotangentTensor 0 e).cotangentTensor e x i (twoFormFrameComponents e B x)) j k = _
  rw [PiLp.add_apply, PiLp.add_apply, cotangentTensor_cotangentTensor_zero_apply, directionalDeriv_piLp_apply hF, directionalDeriv_piLp_apply hFj]
  have h1 : (fun y => twoFormFrameComponents e B y j k) = fun y => B y (e.basisVector j y) (e.basisVector k y) := rfl
  rw [h1, directionalDeriv_clm_apply hBj (hv k), directionalDeriv_clm_apply hBd (hv j)]
  simp only [twoFormFrameComponents, Frame.directionalDeriv, add_apply]
  ring

theorem covariantDeriv_twoFormFrameComponents_cyclic_sum (he : e.IsSmoothOn U) {B : RealFourSpace → BilinearFormSpace} (hB : ContDiffOn ℝ ∞ B U) (hx : x ∈ U)
    (hsk : ∀ v w, B x v w = -B x w v) (i j k : Fin 4) :
    covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (twoFormFrameComponents e B) x i j k + covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (twoFormFrameComponents e B) x j k i +
      covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (twoFormFrameComponents e B) x k i j = extDerivTwoForm B x (e.basisVector i x) (e.basisVector j x) (e.basisVector k x) := by
  have hkey : ∀ a b c, ∑ m, e.connectionCoeff a b m x * B x (e.basisVector m x) (e.basisVector c x) +
      ∑ m, e.connectionCoeff b a m x * B x (e.basisVector c x) (e.basisVector m x) =
      B x (e.directionalDeriv a (e.basisVector b) x) (e.basisVector c x) - B x (e.directionalDeriv b (e.basisVector a) x) (e.basisVector c x) := by
    intro a b c
    rw [← sub_apply, ← map_sub, directionalDeriv_basisVector_sub he hx]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [hsk (e.basisVector c x), ← connectionCoeff_sub_swap]; ring
  rw [covariantDeriv_twoFormFrameComponents_apply he hB hx i j k, covariantDeriv_twoFormFrameComponents_apply he hB hx j k i, covariantDeriv_twoFormFrameComponents_apply he hB hx k i j,
    extDerivTwoForm_apply]
  linear_combination hsk (e.basisVector j x) (e.directionalDeriv i (e.basisVector k) x) + hsk (e.basisVector k x) (e.directionalDeriv j (e.basisVector i) x) +
    hsk (e.basisVector i x) (e.directionalDeriv k (e.basisVector j) x) - hkey i j k - hkey j k i - hkey k i j

end CoordinateFormTransfer
end MonopoleEquations
