import MonopoleEquations.ConnectionsAndCurvature.CoordinateTraceDeterminant
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FrameDivergenceTrace

theorem fderiv_volumeDensity {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} (h : e.IsSmoothOn U) (hx : x ∈ U) (v : RealFourSpace) :
    fderiv ℝ e.volumeDensity x v = -(e.volumeDensity x * coordTrace (e.coframe x ∘L fderiv ℝ e x v)) := by
  have hex : DifferentiableAt ℝ e x := h.differentiableAt h.contDiffOn hx
  have hdet : HasFDerivAt (fun y => (e y).det)
      ((fderiv ℝ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.det) (e x)).comp (fderiv ℝ e x)) x :=
    (differentiableAt_det (e x)).hasFDerivAt.comp x hex.hasFDerivAt
  have hd0 := h.det_ne_zero hx
  have habs := (hasDerivAt_abs hd0).comp_hasFDerivAt x hdet
  have hinv := (hasDerivAt_inv (abs_pos.mpr hd0).ne').comp_hasFDerivAt x habs
  rw [show e.volumeDensity = (fun y : ℝ => y⁻¹) ∘ ((fun y : ℝ => |y|) ∘ fun y => (e y).det) from rfl,
    hinv.fderiv]
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    fderiv_det_apply (h.isInvertible x hx), Frame.coframe]
  show _ = -(|(e x).det|⁻¹ * _)
  have ha : |(e x).det| ≠ 0 := (abs_pos.mpr hd0).ne'
  have hs : (SignType.sign (e x).det : ℝ) * (e x).det = |(e x).det| := sign_mul_self _
  field_simp
  rw [hs]

theorem coordTrace_coframe_comp_comp {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} (h : e.IsSmoothOn U) (hx : x ∈ U)
    (A : RealFourSpace →L[ℝ] RealFourSpace) : coordTrace (e.coframe x ∘L A ∘L e x) = coordTrace A := by
  rw [coordTrace_comp_comm]
  congr 1; ext v; simp [h.frame_apply_coframe hx]

theorem sum_fderiv_apply_single_eq_coordTrace {F : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hF : DifferentiableAt ℝ F x) :
    ∑ m, fderiv ℝ (fun y => F y m) x (EuclideanSpace.single m 1) = coordTrace (fderiv ℝ F x) := by
  simp only [coordTrace]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (fun y => F y m) = (piLpProj ℝ m) ∘ F from rfl,
    ((piLpProj ℝ m).hasFDerivAt.comp x hF.hasFDerivAt).fderiv]
  rfl

theorem fderiv_basisVector {e : Frame} {x : RealFourSpace} (hex : DifferentiableAt ℝ e x) (i : Fin 4) (v : RealFourSpace) :
    fderiv ℝ (e.basisVector i) x v = fderiv ℝ e x v (EuclideanSpace.single i 1) := by
  have := fderiv_clm_apply hex (differentiableAt_const (c := (EuclideanSpace.single i 1 : RealFourSpace)))
  show fderiv ℝ (fun y => e y (EuclideanSpace.single i 1)) x v = _
  rw [this]; simp

theorem sum_structureCoeff_eq_coordTrace_sub {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} (h : e.IsSmoothOn U) (hx : x ∈ U) (k : Fin 4) :
    ∑ i, e.structureCoeff i k i x = coordTrace (fderiv ℝ (e.basisVector k) x) - coordTrace (e.coframe x ∘L fderiv ℝ e x (e.basisVector k x)) := by
  have hex : DifferentiableAt ℝ e x := h.differentiableAt h.contDiffOn hx
  rw [← coordTrace_coframe_comp_comp h hx (fderiv ℝ (e.basisVector k) x)]
  simp only [Frame.structureCoeff, VectorField.lieBracket_eq, map_sub, PiLp.sub_apply, Finset.sum_sub_distrib, coordTrace,
    fderiv_basisVector hex, ContinuousLinearMap.comp_apply]
  rfl

theorem divergence_zero_eq_sum_directionalDeriv_add {e : Frame} {x : RealFourSpace} {w : RealFourSpace → RealFourSpace} (hw : DifferentiableAt ℝ w x) :
    divergence e (0 : Connection ℝ) w x = ∑ i, e.directionalDeriv i (fun y => w y i) x + ∑ i, ∑ k, e.structureCoeff i k i x * w x k := by
  have hc : ∀ i k, e.connectionCoeff i i k x = -e.structureCoeff i k i x := by
    intro i k
    have := Frame.structureCoeff_swap e i i k x
    simp only [Frame.connectionCoeff]; linarith
  unfold divergence
  simp only [covariantDeriv_apply]
  rw [Finset.sum_congr rfl fun i _ => covariantDerivAlong_cotangentTensor_apply (e := e) (Γ := (0 : Connection ℝ)) hw i i]
  simp only [covariantDerivAlong, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero, hc, smul_eq_mul, neg_mul,
    Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_add_distrib]

end FrameDivergenceTrace
open FrameDivergenceTrace

theorem divergenceCoordinateFormula : DivergenceCoordinateFormula := by
  intro e U w h x hx hw
  have hex : DifferentiableAt ℝ e x := h.differentiableAt h.contDiffOn hx
  have hvol : DifferentiableAt ℝ e.volumeDensity x := h.differentiableAt h.contDiffOn_volumeDensity hx
  have hew : DifferentiableAt ℝ (fun y => e y (w y)) x := hex.clm_apply hw
  have hF : DifferentiableAt ℝ (fun y => e.volumeDensity y • e y (w y)) x := hvol.smul hew
  have hr : ∑ m, fderiv ℝ (fun y => e.volumeDensity y * e y (w y) m) x (EuclideanSpace.single m 1) =
      ∑ m, fderiv ℝ (fun y => (e.volumeDensity y • e y (w y)) m) x (EuclideanSpace.single m 1) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
  rw [hr, sum_fderiv_apply_single_eq_coordTrace hF, fderiv_fun_smul hvol hew, fderiv_clm_apply hex hw, coordTrace_add, coordTrace_smul, coordTrace_add,
    coordTrace_smulRight, coordTrace_comp_comm (e x)]
  have h1 : coordTrace (fderiv ℝ w x ∘L e x) = ∑ i, e.directionalDeriv i (fun y => w y i) x := by
    simp only [coordTrace, ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Frame.directionalDeriv_piLp_apply hw]; rfl
  have h2 : coordTrace ((fderiv ℝ e x).flip (w x)) = ∑ k, w x k * coordTrace (fderiv ℝ (e.basisVector k) x) := by
    simp only [coordTrace, ContinuousLinearMap.flip_apply, fderiv_basisVector hex]
    have : ∀ i, fderiv ℝ e x (EuclideanSpace.single i 1) (w x) = ∑ k, w x k •
        fderiv ℝ e x (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) := fun i =>
      Frame.apply_eq_sum_basisVector (fun _ => fderiv ℝ e x (EuclideanSpace.single i 1)) x (w x)
    simp only [this]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have h3 : fderiv ℝ e.volumeDensity x (e x (w x)) = ∑ k, w x k * fderiv ℝ e.volumeDensity x (e.basisVector k x) := by
    rw [Frame.apply_eq_sum_basisVector, map_sum]; simp [smul_eq_mul]
  rw [divergence_zero_eq_sum_directionalDeriv_add hw, h1, h2, h3]
  simp only [fderiv_volumeDensity h hx]
  rw [Finset.sum_comm (f := fun i k => e.structureCoeff i k i x * w x k)]
  simp only [← Finset.sum_mul, sum_structureCoeff_eq_coordTrace_sub h hx]
  rw [mul_add, mul_add, add_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

instance instFactDivergenceCoordinateFormula : Fact DivergenceCoordinateFormula := ⟨divergenceCoordinateFormula⟩

end MonopoleEquations
