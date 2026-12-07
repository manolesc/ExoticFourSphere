import MonopoleEquations.APrioriEstimates.APrioriHypotheses
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace APrioriDepthEstimates

theorem smoothStepUp_eq_one_of_le {a t : ℝ} (h : a ≤ t) : smoothStepUp a t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem smoothStepUp_eq_zero_of_le_sub {a t : ℝ} (h : t ≤ a - 1 / 4) : smoothStepUp a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem smoothStepUp_nonneg (a t : ℝ) : 0 ≤ smoothStepUp a t := Real.smoothTransition.nonneg _
theorem smoothStepUp_le_one (a t : ℝ) : smoothStepUp a t ≤ 1 := Real.smoothTransition.le_one _
theorem stepCutoff_eq_one_of_le {a t : ℝ} (h : t ≤ a) : stepCutoff a t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem stepCutoff_nonneg (a t : ℝ) : 0 ≤ stepCutoff a t := Real.smoothTransition.nonneg _

theorem abs_matrix_entry_le_norm (L : RealFourSpace →L[ℝ] RealFourSpace) (m i : Fin 4) :
    |LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (L : RealFourSpace →ₗ[ℝ] RealFourSpace) m i| ≤ ‖L‖ := by
  rw [LinearMap.toMatrix_apply]
  calc _ = ‖L (EuclideanSpace.single i 1) m‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖L (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖L‖ * ‖(EuclideanSpace.single i 1 : RealFourSpace)‖ := L.le_opNorm _
    _ = ‖L‖ := by simp

theorem abs_det_le_norm_pow_four (L : RealFourSpace →L[ℝ] RealFourSpace) : |L.det| ≤ 24 * ‖L‖ ^ 4 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h1 : L.det = (LinearMap.toMatrix b b (L : RealFourSpace →ₗ[ℝ] RealFourSpace)).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [h1]
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := LinearMap.toMatrix b b (L : RealFourSpace →ₗ[ℝ] RealFourSpace))
    (x := ‖L‖) (fun i j => abs_matrix_entry_le_norm L i j)
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  simp only [AbsoluteValue.abs_apply, nsmul_eq_mul, Fintype.card_fin] at this
  rw [h24] at this
  exact this

theorem det_mul_det_coframe_eq_one (e : Frame) (x : RealFourSpace) (h : (e x).IsInvertible) :
    (e x).det * (e.coframe x).det = 1 := by
  have h2 : ((e x) ∘L (e x).inverse).det = 1 := by
    rw [h.self_comp_inverse]
    show LinearMap.det (LinearMap.id : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1
    exact LinearMap.det_id
  have h3 : ((e x) ∘L (e x).inverse).det = (e x).det * ((e x).inverse).det :=
    LinearMap.det_comp _ _
  rw [h3] at h2
  exact h2

theorem volumeDensity_nonneg_and_le_of_frameBoundedOn {e : Frame} {S : Set RealFourSpace} {K : ℝ} (he : e.IsSmoothOn S) (hb : FrameBoundedOn e S 0 K) :
    ∀ x ∈ S, 0 ≤ e.volumeDensity x ∧ e.volumeDensity x ≤ 24 * K ^ 4 := by
  intro x hx
  have hco : ‖e.coframe x‖ ≤ K := (hb x hx).1
  have hm := det_mul_det_coframe_eq_one e x (he.isInvertible x hx)
  have hm' : |(e x).det| * |(e.coframe x).det| = 1 := by rw [← abs_mul, hm, abs_one]
  have hpos : 0 < |(e x).det| := by
    rcases (abs_nonneg (e x).det).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hm'; exact absurd hm' zero_ne_one
  have hvol : e.volumeDensity x = |(e.coframe x).det| := by
    rw [Frame.volumeDensity]; field_simp; linarith
  refine ⟨by rw [hvol]; exact abs_nonneg _, ?_⟩
  rw [hvol]
  have hd2 := abs_det_le_norm_pow_four (e.coframe x)
  have hp2 : ‖e.coframe x‖ ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hco 4
  nlinarith

theorem continuousOn_volumeDensity {e : Frame} {S : Set RealFourSpace} (he : e.IsSmoothOn S) : ContinuousOn e.volumeDensity S := by
  have hc : ContinuousOn (fun x => (e x).det) S :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn
  refine (hc.abs).inv₀ fun x hx => ?_
  have hm := det_mul_det_coframe_eq_one e x (he.isInvertible x hx)
  intro h0
  rw [abs_eq_zero] at h0
  rw [h0, zero_mul] at hm
  exact zero_ne_one hm

theorem frameBoundedOn_mono {e : Frame} {S : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K) (hK : K ≤ K') :
    FrameBoundedOn e S k K' := fun x hx => ⟨(h x hx).1.trans hK, fun j hj => ((h x hx).2 j hj).trans hK⟩
theorem functionBoundedOn_mono {u : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn u S k K) (hK : K ≤ K') :
    IteratedFDerivBoundedOn u S k K' := fun x hx j hj => (h x hx j hj).trans hK
theorem isApproxParallelComplexStructureAt_mono {e : Frame} {f : RealFourSpace → ℝ} {ε ε' : ℝ} {x : RealFourSpace} (h : e.IsApproxParallelComplexStructureAt f ε x) (hε : ε ≤ ε') :
    e.IsApproxParallelComplexStructureAt f ε' x := ⟨h.1.trans hε, h.2.1.trans hε, h.2.2.trans hε⟩

theorem isPinnedSolution_congr {D : LocalConfiguration 2 2 RepresentationSpace} {n : RepresentationSpace → RankTwoGaugeAlgebra} {f ρ lam ρ' lam' : RealFourSpace → ℝ} (h : D.IsPinnedSolution n f ρ lam)
    (hρ : ∀ x ∈ D.domain, ρ x = ρ' x) (hl : ∀ x ∈ D.domain, lam x = lam' x) (hρ' : ContDiffOn ℝ ∞ ρ' D.domain)
    (hl' : ContDiffOn ℝ ∞ lam' D.domain) : D.IsPinnedSolution n f ρ' lam' where
  isSmooth := h.isSmooth
  contDiffOn_f := h.contDiffOn_f
  contDiffOn_rho := hρ'
  contDiffOn_lam := hl'
  curvatureResidual_eq a x hx := by rw [h.curvatureResidual_eq a x hx]; simp only [curvatureEquationRhs, hρ x hx, hl x hx]
  chiralOperator_eq x hx := by rw [h.chiralOperator_eq x hx]; simp only [chiralEquationRhs, hρ x hx]

theorem potential_nonneg [Fact DoubletFirstMomentNormSqDecomp] (v : RepresentationSpace) : 0 ≤ seedOrbitPolynomial v := by
  have := ((Fact.out : DoubletFirstMomentNormSqDecomp) 1 3 v).2 le_rfl (by norm_num)
  unfold seedOrbitPolynomial; positivity

theorem defect_nonneg [Fact DoubletFirstMomentNormSqDecomp] (e : Frame) (f : RealFourSpace → ℝ) (A : GaugePotential 2 2) (Ψ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) :
    0 ≤ defectDensity e f A Ψ x := by
  unfold defectDensity; have := potential_nonneg (Ψ x); positivity

end APrioriDepthEstimates
end MonopoleEquations
