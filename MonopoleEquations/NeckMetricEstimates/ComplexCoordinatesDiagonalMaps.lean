import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm

def complexInlCLM : ℂ →L[ℝ] RealFourSpace := (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘L ContinuousLinearMap.inl ℝ ℂ ℂ
def complexInrCLM : ℂ →L[ℝ] RealFourSpace := (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ

theorem complexInlCLM_apply (s : ℂ) : complexInlCLM s = complexPairToRealFourSpace (s, 0) := rfl
theorem complexInrCLM_apply (s : ℂ) : complexInrCLM s = complexPairToRealFourSpace (0, s) := rfl

theorem firstComplexCoord_eq (v : RealFourSpace) : firstComplexCoord v = (realFourSpaceToComplexPair v).1 := by
  apply Complex.ext <;> simp [firstComplexCoord, realFourSpaceToComplexPair]
theorem secondComplexCoord_eq (v : RealFourSpace) : secondComplexCoord v = (realFourSpaceToComplexPair v).2 := by
  apply Complex.ext <;> simp [secondComplexCoord, realFourSpaceToComplexPair]

theorem complexPairToRealFourSpace_add (a b : ℂ × ℂ) : complexPairToRealFourSpace (a + b) = complexPairToRealFourSpace a + complexPairToRealFourSpace b := by
  rw [← complexPairCLE_apply, ← complexPairCLE_apply, ← complexPairCLE_apply, map_add]

theorem eq_complexInlCLM_add_complexInrCLM (v : RealFourSpace) : v = complexInlCLM (firstComplexCoord v) + complexInrCLM (secondComplexCoord v) := by
  rw [complexInlCLM_apply, complexInrCLM_apply, ← complexPairToRealFourSpace_add, firstComplexCoord_eq, secondComplexCoord_eq]
  conv_lhs => rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair v]
  simp

theorem firstComplexCoord_complexInlCLM (s : ℂ) : firstComplexCoord (complexInlCLM s) = s := by rw [firstComplexCoord_eq, complexInlCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem secondComplexCoord_complexInlCLM (s : ℂ) : secondComplexCoord (complexInlCLM s) = 0 := by rw [secondComplexCoord_eq, complexInlCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem firstComplexCoord_complexInrCLM (s : ℂ) : firstComplexCoord (complexInrCLM s) = 0 := by rw [firstComplexCoord_eq, complexInrCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem secondComplexCoord_complexInrCLM (s : ℂ) : secondComplexCoord (complexInrCLM s) = s := by rw [secondComplexCoord_eq, complexInrCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_sq_eq_norm_sq_complexCoords (v : RealFourSpace) : ‖v‖ ^ 2 = ‖firstComplexCoord v‖ ^ 2 + ‖secondComplexCoord v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), norm_sq_eq_re_sq_add_im_sq, norm_sq_eq_re_sq_add_im_sq,
    firstComplexCoord_eq, secondComplexCoord_eq]
  simp [realFourSpaceToComplexPair, Fin.sum_univ_four]; ring

theorem norm_secondComplexCoord_le (v : RealFourSpace) : ‖secondComplexCoord v‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_norm_sq_complexCoords v
  nlinarith [sq_nonneg ‖firstComplexCoord v‖, norm_nonneg (secondComplexCoord v), norm_nonneg v]

theorem norm_complexInrCLM (s : ℂ) : ‖complexInrCLM s‖ = ‖s‖ := by
  have h := norm_sq_eq_norm_sq_complexCoords (complexInrCLM s)
  rw [firstComplexCoord_complexInrCLM, secondComplexCoord_complexInrCLM, norm_zero] at h
  nlinarith [norm_nonneg (complexInrCLM s), norm_nonneg s, sq_nonneg (‖complexInrCLM s‖ - ‖s‖), sq_nonneg (‖complexInrCLM s‖ + ‖s‖)]

theorem ofComplexCoords_apply (l m : RealFourSpace →L[ℝ] ℂ) (y : RealFourSpace) : ofComplexCoords l m y = complexPairToRealFourSpace (l y, m y) := by
  ext i; fin_cases i <;> simp [ofComplexCoords, complexPairToRealFourSpace]

theorem firstComplexCoord_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) (y : RealFourSpace) : firstComplexCoord (ofComplexCoords l m y) = l y := by
  rw [ofComplexCoords_apply, firstComplexCoord_eq, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem secondComplexCoord_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) (y : RealFourSpace) : secondComplexCoord (ofComplexCoords l m y) = m y := by
  rw [ofComplexCoords_apply, secondComplexCoord_eq, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem ofComplexCoords_eq_comp_prod (l m : RealFourSpace →L[ℝ] ℂ) : ofComplexCoords l m = (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace) ∘L (l.prod m) := by
  ext1 y; rw [ofComplexCoords_apply]; rfl

theorem ext_complexCoords {v w : RealFourSpace} (h1 : firstComplexCoord v = firstComplexCoord w) (h2 : secondComplexCoord v = secondComplexCoord w) : v = w := by
  rw [eq_complexInlCLM_add_complexInrCLM v, eq_complexInlCLM_add_complexInrCLM w, h1, h2]

theorem clm_ext_complexCoords {T T' : RealFourSpace →L[ℝ] RealFourSpace} (h1 : ∀ v, firstComplexCoord (T v) = firstComplexCoord (T' v)) (h2 : ∀ v, secondComplexCoord (T v) = secondComplexCoord (T' v)) :
    T = T' := by
  ext1 v; exact ext_complexCoords (h1 v) (h2 v)

theorem ofComplexCoords_complexCoords_eq_one : ofComplexCoords firstComplexCoord secondComplexCoord = 1 := by
  refine clm_ext_complexCoords (fun v => ?_) (fun v => ?_) <;> simp [firstComplexCoord_ofComplexCoords, secondComplexCoord_ofComplexCoords]

def diagonalCLM (a b : ℝ) : RealFourSpace →L[ℝ] RealFourSpace := realMatrixActionCLM !![a, 0; 0, b]

theorem realFourSpaceToComplexPair_diagonalCLM (a b : ℝ) (v : RealFourSpace) : realFourSpaceToComplexPair (diagonalCLM a b v) = ((a : ℂ) * (realFourSpaceToComplexPair v).1, (b : ℂ) * (realFourSpaceToComplexPair v).2) := by
  rw [diagonalCLM, ((multiplicityCalculus.realMatrixActionCLM_spec !![a, 0; 0, b] 1).2.2.2.2.2 v)]; simp

theorem firstComplexCoord_diagonalCLM (a b : ℝ) (v : RealFourSpace) : firstComplexCoord (diagonalCLM a b v) = a * firstComplexCoord v := by rw [firstComplexCoord_eq, firstComplexCoord_eq, realFourSpaceToComplexPair_diagonalCLM]
theorem secondComplexCoord_diagonalCLM (a b : ℝ) (v : RealFourSpace) : secondComplexCoord (diagonalCLM a b v) = b * secondComplexCoord v := by rw [secondComplexCoord_eq, secondComplexCoord_eq, realFourSpaceToComplexPair_diagonalCLM]

theorem diagonalCLM_complexStructure (a b : ℝ) (v : RealFourSpace) : diagonalCLM a b (complexStructure v) = complexStructure (diagonalCLM a b v) :=
  (multiplicityCalculus.realMatrixActionCLM_spec !![a, 0; 0, b] 1).1 v

theorem normalizesComplexStructure_diagonalCLM (a b : ℝ) : NormalizesComplexStructure (diagonalCLM a b) := Or.inl (diagonalCLM_complexStructure a b)

theorem inner_diagonalCLM_left (a b : ℝ) (v w : RealFourSpace) : ⟪diagonalCLM a b v, w⟫ = ⟪v, diagonalCLM a b w⟫ := by
  simp [diagonalCLM, realMatrixActionCLM, PiLp.inner_apply, Fin.sum_univ_four]; ring

theorem isInvertible_diagonalCLM {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : (diagonalCLM a b).IsInvertible := by
  have h := (multiplicityCalculus.realMatrixActionCLM_spec !![a, 0; 0, b] 1).2.2.2.2.1
  apply h; rw [Matrix.det_fin_two_of]; simpa using mul_ne_zero ha hb

theorem hasFDerivAt_triangularMap_of_differentiableAt (a : ℝ) (f g : ℂ → ℂ) (y : RealFourSpace) (hf : DifferentiableAt ℝ f (realFourSpaceToComplexPair y).2)
    (hg : DifferentiableAt ℝ g (realFourSpaceToComplexPair y).2) :
    HasFDerivAt (fun x => complexPairToRealFourSpace ((a : ℂ) * (realFourSpaceToComplexPair x).1 + f (realFourSpaceToComplexPair x).2, g (realFourSpaceToComplexPair x).2))
      (ofComplexCoords (a • firstComplexCoord + fderiv ℝ f (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord) (fderiv ℝ g (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord)) y := by
  have e : (fun x => complexPairToRealFourSpace ((a : ℂ) * (realFourSpaceToComplexPair x).1 + f (realFourSpaceToComplexPair x).2, g (realFourSpaceToComplexPair x).2)) =
      fun x => complexPairCLE ((a • firstComplexCoord) x + f (secondComplexCoord x), g (secondComplexCoord x)) := by
    funext x; rw [complexPairCLE_apply, secondComplexCoord_eq]; congr 2
    simp [firstComplexCoord_eq, Complex.real_smul]
  rw [e, ofComplexCoords_eq_comp_prod]
  have h2 : secondComplexCoord y = (realFourSpaceToComplexPair y).2 := secondComplexCoord_eq y
  have hf' : HasFDerivAt (fun x => f (secondComplexCoord x)) (fderiv ℝ f (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord) y := by
    rw [← h2]; exact (h2 ▸ hf).hasFDerivAt.comp y secondComplexCoord.hasFDerivAt
  have hg' : HasFDerivAt (fun x => g (secondComplexCoord x)) (fderiv ℝ g (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord) y := by
    rw [← h2]; exact (h2 ▸ hg).hasFDerivAt.comp y secondComplexCoord.hasFDerivAt
  have := HasFDerivAt.prodMk ((a • firstComplexCoord).hasFDerivAt.add hf') hg'
  exact (complexPairCLE : (ℂ × ℂ) →L[ℝ] RealFourSpace).hasFDerivAt.comp y this

end ScaledCoframeBounds
end MonopoleEquations
