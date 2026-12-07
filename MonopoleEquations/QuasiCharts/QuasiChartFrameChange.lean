import MonopoleEquations.QuasiCharts.QuasiChartDefinition
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace QuasiChartConstruction
open TubeModelGeometry

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem comp_inverse_eq_one_of_isInvertible {f : V →L[ℝ] V} (h : f.IsInvertible) : f ∘L f.inverse = 1 := by
  rcases h with ⟨M, rfl⟩; ext v; simp

theorem inverse_comp_eq_one_of_isInvertible {f : V →L[ℝ] V} (h : f.IsInvertible) : f.inverse ∘L f = 1 := by
  rcases h with ⟨M, rfl⟩; ext v; simp

theorem apply_inverse_of_isInvertible {f : V →L[ℝ] V} (h : f.IsInvertible) (v : V) : f (f.inverse v) = v := by
  rcases h with ⟨M, rfl⟩; simp

theorem isInvertible_of_det_ne_zero [FiniteDimensional ℝ V] {f : V →L[ℝ] V} (h : f.det ≠ 0) : f.IsInvertible := by
  refine ⟨(LinearMap.equivOfDetNeZero (f : V →ₗ[ℝ] V) h).toContinuousLinearEquiv, ?_⟩
  ext v; simp [LinearMap.equivOfDetNeZero]
end

def quasiChartConstPart (k : ℤ) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![0, x 1 - 2 * k / 3 * relativeArgSubCutoff (evenCoordsToComplex x) x, 0, x 3]

def quasiChartDiagPart (K l ε : ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  diagonalCLM ![0, quasiChartRadius K / (l * Real.cosh (x 0)), 0, quasiChartRadius K / (ε * Real.cosh (x 2))]

def quasiChartComposite (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) : RealFourSpace := complexToEvenCoordsCLM (modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ)) + quasiChartConstPart k x + quasiChartDiagPart K l ε x ξ

theorem modelCoord_quasiChart (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) :
    modelCoord k (evenCoordsToComplex x) (quasiChart K k l ε x ξ) = quasiChartComposite K k l ε x ξ := by
  ext i; fin_cases i
  · simp [modelCoord, quasiChartComposite, quasiChartConstPart, quasiChartDiagPart, evenCoordsToComplex_quasiChart]
  · simp [modelCoord, quasiChartComposite, quasiChartConstPart, quasiChartDiagPart, evenCoordsToComplex_quasiChart, quasiChart_apply_one, relativeArgSubCutoff, evenCoordsToComplex_add_quasiChartLinearPart]; ring
  · simp [modelCoord, quasiChartComposite, quasiChartConstPart, quasiChartDiagPart, evenCoordsToComplex_quasiChart]
  · simp [modelCoord, quasiChartComposite, quasiChartConstPart, quasiChartDiagPart, quasiChart_apply_three]

theorem evenCoordsToComplex_quasiChartComposite (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) : evenCoordsToComplex (quasiChartComposite K k l ε x ξ) = modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ) := by
  apply Complex.ext <;> simp [quasiChartComposite, quasiChartConstPart, quasiChartDiagPart, evenCoordsToComplex]

theorem hasFDerivAt_quasiChartPlaneCoord (K : ℝ) (z₀ : ℂ) (ξ : RealFourSpace) : HasFDerivAt (quasiChartPlaneCoord K z₀) (quasiChartRadius K • evenCoordsToComplexCLM) ξ :=
  (quasiChartRadius K • evenCoordsToComplexCLM).hasFDerivAt.const_add z₀

def fderivQuasiChartComposite (K l ε : ℝ) (x ξ : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  complexToEvenCoordsCLM ∘L fderiv ℝ modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ) ∘L (quasiChartRadius K • evenCoordsToComplexCLM) + quasiChartDiagPart K l ε x

theorem hasFDerivAt_quasiChartComposite (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace)
    (hz : DifferentiableAt ℝ modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ)) :
    HasFDerivAt (quasiChartComposite K k l ε x) (fderivQuasiChartComposite K l ε x ξ) ξ := by
  have h1 := complexToEvenCoordsCLM.hasFDerivAt.comp ξ (hz.hasFDerivAt.comp ξ (hasFDerivAt_quasiChartPlaneCoord K (evenCoordsToComplex x) ξ))
  exact (h1.add_const (quasiChartConstPart k x)).add (quasiChartDiagPart K l ε x).hasFDerivAt

def quasiChartFrame (K : ℝ) (z₀ : ℂ) (ξ : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  complexToEvenCoordsCLM ∘L (((quasiChartRadius K)⁻¹ * Real.exp (-logConformalFactor (modelCoordinate (quasiChartPlaneCoord K z₀ ξ)))) • (fderiv ℝ modelCoordinate (quasiChartPlaneCoord K z₀ ξ)).inverse) ∘L evenCoordsToComplexCLM +
  diagonalCLM ![0, Real.cosh z₀.re / (quasiChartRadius K * coshReWeight (modelCoordinate (quasiChartPlaneCoord K z₀ ξ))), 0, Real.cosh z₀.im / (quasiChartRadius K * coshImWeight (modelCoordinate (quasiChartPlaneCoord K z₀ ξ)))]

theorem evenCoordsToComplexCLM_diagonalCLM_odd_eq_zero (a b : ℝ) (v : RealFourSpace) : evenCoordsToComplexCLM (diagonalCLM ![0, a, 0, b] v) = 0 :=
  Complex.ext (by simp) (by simp)

theorem evenCoordsToComplexCLM_quasiChartFrame (K : ℝ) (z₀ : ℂ) (ξ v : RealFourSpace) : evenCoordsToComplexCLM (quasiChartFrame K z₀ ξ v) =
    ((quasiChartRadius K)⁻¹ * Real.exp (-logConformalFactor (modelCoordinate (quasiChartPlaneCoord K z₀ ξ)))) • (fderiv ℝ modelCoordinate (quasiChartPlaneCoord K z₀ ξ)).inverse (evenCoordsToComplexCLM v) := by
  simp only [quasiChartFrame, add_apply, ContinuousLinearMap.comp_apply, map_add, evenCoordsToComplexCLM_complexToEvenCoordsCLM,
    evenCoordsToComplexCLM_diagonalCLM_odd_eq_zero, add_zero, smul_apply]

theorem scaledModelFrame_apply (l ε : ℝ) (y v : RealFourSpace) (i : Fin 4) : scaledModelFrame l ε y v i = ![Real.exp (-logConformalFactor (evenCoordsToComplex y)),
    (l * coshReWeight (evenCoordsToComplex y))⁻¹, Real.exp (-logConformalFactor (evenCoordsToComplex y)), (ε * coshImWeight (evenCoordsToComplex y))⁻¹] i * v i := by
  simp [scaledModelFrame]

theorem fderivQuasiChartComposite_comp_quasiChartFrame (hM : IsModelMetric) (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace) (hl : 0 < l) (hε : 0 < ε)
    (hW : (fderiv ℝ modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ)).IsInvertible) :
    fderivQuasiChartComposite K l ε x ξ ∘L quasiChartFrame K (evenCoordsToComplex x) ξ = scaledModelFrame l ε (quasiChartComposite K k l ε x ξ) := by
  have hr := (quasiChartRadius_pos K).ne'
  have hP := (hM.cosh_bounds (modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ))).1
  have hQ := (hM.cosh_bounds (modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ))).2.2.2.1
  have hc0 := Real.cosh_pos (x 0)
  have hc2 := Real.cosh_pos (x 2)
  have key : ∀ v, fderiv ℝ modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ) ((quasiChartRadius K • evenCoordsToComplexCLM) (quasiChartFrame K (evenCoordsToComplex x) ξ v)) =
      Real.exp (-logConformalFactor (modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ))) • evenCoordsToComplexCLM v := by
    intro v
    rw [smul_apply, evenCoordsToComplexCLM_quasiChartFrame, smul_smul, map_smul, apply_inverse_of_isInvertible hW, ← mul_assoc,
      mul_inv_cancel₀ hr, one_mul]
  ext v i
  have hv := key v
  simp only [fderivQuasiChartComposite, add_apply, ContinuousLinearMap.comp_apply] at hv ⊢
  rw [hv, scaledModelFrame_apply, evenCoordsToComplex_quasiChartComposite]
  fin_cases i
  · simp [quasiChartDiagPart, -Complex.real_smul]
  · simp [quasiChartDiagPart, quasiChartFrame]; field_simp
  · simp [quasiChartDiagPart, -Complex.real_smul]
  · simp [quasiChartDiagPart, quasiChartFrame]; field_simp

theorem contDiffAt_quasiChart_of_mem_slitPlane (hA : ArgumentFormProperties) (K : ℝ) (k : ℤ) (l ε : ℝ) (x ξ : RealFourSpace)
    (h : quasiChartPlaneCoord K (evenCoordsToComplex x) ξ / evenCoordsToComplex x ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ (quasiChart K k l ε x) ξ := by
  have h1 : ContDiffAt ℝ ∞ (relativeArgSubCutoff (evenCoordsToComplex x)) (x + quasiChartLinearPart K l ε x ξ) :=
    (hA.fderiv_arg_sub_correction_eq_form (evenCoordsToComplex x) _ (by rwa [evenCoordsToComplex_add_quasiChartLinearPart])).1.self_of_nhds
  have h2 : ContDiffAt ℝ ∞ (fun ξ => x + quasiChartLinearPart K l ε x ξ) ξ :=
    contDiffAt_const.add (quasiChartLinearPart K l ε x).contDiff.contDiffAt
  have h3 := h1.comp ξ h2
  exact h2.add ((contDiffAt_const.mul (h3.sub contDiffAt_const)).smul contDiffAt_const)

theorem frameChange_quasiChart_eq_one (hZ : IsRadialChange) (hM : IsModelMetric) (hA : ArgumentFormProperties) (hF : AdaptedChartFrameProperties) (K : ℝ) (k : ℤ) (l ε : ℝ)
    (x ξ : RealFourSpace) (hl : 0 < l) (hε : 0 < ε) (hw : quasiChartPlaneCoord K (evenCoordsToComplex x) ξ ≠ 0)
    (hsl : quasiChartPlaneCoord K (evenCoordsToComplex x) ξ / evenCoordsToComplex x ∈ Complex.slitPlane) :
    frameChange (quasiChartFrame K (evenCoordsToComplex x)) (adaptedFrame k l ε) (quasiChart K k l ε x) ξ = 1 := by
  set y := quasiChart K k l ε x ξ with hy
  have hyU : y ∈ adaptedDomain := by show evenCoordsToComplex y ≠ 0; rw [hy, evenCoordsToComplex_quasiChart]; exact hw
  have hsl' : evenCoordsToComplex y / evenCoordsToComplex x ∈ Complex.slitPlane := by rw [hy, evenCoordsToComplex_quasiChart]; exact hsl
  obtain ⟨hA1, -, -, -, -, hL⟩ := hF k
  obtain ⟨hsA, -, hsW, -, hpt⟩ := hL l ε hl hε
  obtain ⟨-, hcg, -, -⟩ := hpt y hyU
  obtain ⟨-, -, hPsi⟩ := hA1 y hyU
  have hcg1 := (hcg (evenCoordsToComplex x) hsl').2
  obtain ⟨hsm, -⟩ := hPsi (evenCoordsToComplex x) hsl'
  have hztd : DifferentiableAt ℝ modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ) :=
    ((hZ.smooth_of_ne_zero _ hw).2.1.self_of_nhds).differentiableAt (by simp)
  have hWi : (fderiv ℝ modelCoordinate (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ)).IsInvertible :=
    isInvertible_of_det_ne_zero (hZ.smooth_of_ne_zero _ hw).2.2.2.2.2.ne'
  have hφd : DifferentiableAt ℝ (quasiChart K k l ε x) ξ := (contDiffAt_quasiChart_of_mem_slitPlane hA K k l ε x ξ hsl).differentiableAt (by simp)
  have hPd : DifferentiableAt ℝ (modelCoord k (evenCoordsToComplex x)) y := hsm.self_of_nhds.differentiableAt (by simp)
  have hchain : fderiv ℝ (modelCoord k (evenCoordsToComplex x)) y ∘L fderiv ℝ (quasiChart K k l ε x) ξ = fderivQuasiChartComposite K l ε x ξ := by
    rw [← fderiv_comp ξ hPd hφd]
    have : modelCoord k (evenCoordsToComplex x) ∘ quasiChart K k l ε x = quasiChartComposite K k l ε x := funext fun ξ => modelCoord_quasiChart K k l ε x ξ
    rw [this]; exact (hasFDerivAt_quasiChartComposite K k l ε x ξ hztd).fderiv
  have hPy : modelCoord k (evenCoordsToComplex x) y = quasiChartComposite K k l ε x ξ := modelCoord_quasiChart K k l ε x ξ
  have hMU : quasiChartComposite K k l ε x ξ ∈ adaptedDomain := by
    show evenCoordsToComplex _ ≠ 0; rw [evenCoordsToComplex_quasiChartComposite]; exact (hZ.smooth_of_ne_zero _ hw).2.2.2.2.1
  have hEi := hsA.isInvertible y hyU
  have hWv := hsW.isInvertible _ hMU
  unfold frameChange Frame.coframe at hcg1 ⊢
  rw [hPy] at hcg1
  have hE : (adaptedFrame k l ε y).inverse = (scaledModelFrame l ε (quasiChartComposite K k l ε x ξ)).inverse ∘L fderiv ℝ (modelCoord k (evenCoordsToComplex x)) y := by
    have := congrArg (fun T => T ∘L (adaptedFrame k l ε y).inverse) hcg1
    simp only [ContinuousLinearMap.comp_assoc, comp_inverse_eq_one_of_isInvertible hEi, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at this
    exact this.symm
  rw [hE, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc _ _ (quasiChartFrame K (evenCoordsToComplex x) ξ), hchain,
    fderivQuasiChartComposite_comp_quasiChartFrame hM K k l ε x ξ hl hε hWi, inverse_comp_eq_one_of_isInvertible hWv]

end QuasiChartConstruction
end MonopoleEquations
