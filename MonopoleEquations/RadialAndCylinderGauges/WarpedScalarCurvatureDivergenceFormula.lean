import MonopoleEquations.RadialAndCylinderGauges.WarpedScalarCurvatureFormula
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedScalarCurvature
open PlanarFieldEquations

def complexCoordCLM : RealFourSpace →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := planeComplexCoord
    map_add' := fun a b => by apply Complex.ext <;> simp [planeComplexCoord]
    map_smul' := fun c a => by apply Complex.ext <;> simp [planeComplexCoord] }

def complexEmbeddingCLM : ℂ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := complexEmbedding
    map_add' := fun a b => by ext i; fin_cases i <;> simp [complexEmbedding]
    map_smul' := fun c a => by ext i; fin_cases i <;> simp [complexEmbedding] }

theorem complexCoordCLM_apply (x : RealFourSpace) : complexCoordCLM x = planeComplexCoord x := rfl
theorem complexEmbeddingCLM_apply (u : ℂ) : complexEmbeddingCLM u = complexEmbedding u := rfl

theorem complexCoord_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem fderiv_comp_complexCoord (G : ℂ → ℝ) (z : ℂ) (v : RealFourSpace) :
    fderiv ℝ (fun y => G (planeComplexCoord y)) (complexEmbedding z) v = fderiv ℝ G z (planeComplexCoord v) := by
  by_cases hG : DifferentiableAt ℝ G z
  · have hG' : DifferentiableAt ℝ G (complexCoordCLM (complexEmbedding z)) := by rw [complexCoordCLM_apply, complexCoord_complexEmbedding]; exact hG
    have h := hG'.hasFDerivAt.comp (complexEmbedding z) complexCoordCLM.hasFDerivAt
    rw [show (fun y => G (planeComplexCoord y)) = G ∘ complexCoordCLM from rfl, h.fderiv]
    simp [complexCoordCLM_apply, complexCoord_complexEmbedding]
  · have hn : ¬ DifferentiableAt ℝ (fun y => G (planeComplexCoord y)) (complexEmbedding z) := by
      intro hd
      apply hG
      have hd' : DifferentiableAt ℝ (fun y => G (planeComplexCoord y)) (complexEmbeddingCLM z) := hd
      have := hd'.comp z complexEmbeddingCLM.differentiableAt
      have e : (fun y => G (planeComplexCoord y)) ∘ complexEmbeddingCLM = G := by
        funext u
        simp [complexEmbeddingCLM_apply, complexCoord_complexEmbedding]
      rw [e] at this
      exact this
    rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hG]
    simp

variable {m : WarpedMetric} {U : Set ℂ} {z : ℂ}

theorem volumeDensity_mul_divergence_eq [Fact WarpedFrameFormulas] (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) (w : ℂ → RealFourSpace)
    (hw : DifferentiableAt ℝ w z) :
    m.volumeDensity z * divergence m.orthonormalFrame (0 : Connection ℝ) (fun x => w (planeComplexCoord x)) (complexEmbedding z) =
      derivAlongReal (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * w y 0) z +
        derivAlongImag (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * w y 2) z := by
  obtain ⟨he, hpl, hpz, hx⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  have hxz : planeComplexCoord (complexEmbedding z) = z := hpl z
  have hxO : complexEmbedding z ∈ planeComplexCoord ⁻¹' U := by simp only [Set.mem_preimage, hxz, hz]
  have hO : IsOpen (planeComplexCoord ⁻¹' U) := hm.isOpen.preimage hpz.continuous
  have hw' : DifferentiableAt ℝ (fun x => w (planeComplexCoord x)) (complexEmbedding z) := by
    have : DifferentiableAt ℝ w (complexCoordCLM (complexEmbedding z)) := by rw [complexCoordCLM_apply, hxz]; exact hw
    exact this.comp (complexEmbedding z) complexCoordCLM.differentiableAt
  have hv : m.volumeDensity z = m.orthonormalFrame.volumeDensity (complexEmbedding z) := by rw [(hx _ (hxz ▸ hz)).1, hxz]
  rw [hv, @Fact.out DivergenceCoordinateFormula _ m.orthonormalFrame (planeComplexCoord ⁻¹' U) (fun x => w (planeComplexCoord x)) he (complexEmbedding z) hxO hw']
  have hk : ∀ k : Fin 4, fderiv ℝ (fun y => m.orthonormalFrame.volumeDensity y * m.orthonormalFrame y (w (planeComplexCoord y)) k) (complexEmbedding z)
      (EuclideanSpace.single k 1) =
      fderiv ℝ (fun u => m.volumeDensity u * m.frameScales u k * w u k) z (planeComplexCoord (EuclideanSpace.single k 1)) := by
    intro k
    have hev : (fun y => m.orthonormalFrame.volumeDensity y * m.orthonormalFrame y (w (planeComplexCoord y)) k) =ᶠ[𝓝 (complexEmbedding z)]
        fun y => (fun u => m.volumeDensity u * m.frameScales u k * w u k) (planeComplexCoord y) :=
      Filter.eventually_of_mem (hO.mem_nhds hxO) fun y hy => by
        dsimp only
        rw [(hx y hy).1]
        simp [WarpedMetric.orthonormalFrame]
        ring
    rw [hev.fderiv_eq]
    exact fderiv_comp_complexCoord (fun u => m.volumeDensity u * m.frameScales u k * w u k) z _
  have p0 : planeComplexCoord (EuclideanSpace.single 0 1) = 1 := by apply Complex.ext <;> simp [planeComplexCoord]
  have p1 : planeComplexCoord (EuclideanSpace.single 1 1) = 0 := by apply Complex.ext <;> simp [planeComplexCoord]
  have p2 : planeComplexCoord (EuclideanSpace.single 2 1) = Complex.I := by apply Complex.ext <;> simp [planeComplexCoord]
  have p3 : planeComplexCoord (EuclideanSpace.single 3 1) = 0 := by apply Complex.ext <;> simp [planeComplexCoord]
  simp only [Fin.sum_univ_four, hk, p0, p1, p2, p3, map_zero, add_zero]
  have f0 : (fun u => m.volumeDensity u * m.frameScales u 0 * w u 0) = fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * w y 0 := by
    funext u
    simp only [WarpedMetric.volumeDensity, WarpedMetric.frameScales]
    simp only [Matrix.cons_val_zero]
    rw [show Real.exp (m.logConformalFactor u) = Real.exp (2 * m.logConformalFactor u) * Real.exp (-m.logConformalFactor u) by
      rw [← Real.exp_add]; ring_nf]
    ring
  have f2 : (fun u => m.volumeDensity u * m.frameScales u 2 * w u 2) = fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * w y 2 := by
    funext u
    rw [show m.frameScales u 2 = Real.exp (-m.logConformalFactor u) from rfl, WarpedMetric.volumeDensity]
    rw [show Real.exp (m.logConformalFactor u) = Real.exp (2 * m.logConformalFactor u) * Real.exp (-m.logConformalFactor u) by
      rw [← Real.exp_add]; ring_nf]
    ring
  rw [f0, f2]
  rfl

theorem scalarCurvature_eq_derivAlong [Fact WarpedFrameFormulas] (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U) :
    m.scalarCurvature z = Real.exp (-2 * m.logConformalFactor z) * (-2 * (derivAlongReal (derivAlongReal m.logConformalFactor) z + derivAlongImag (derivAlongImag m.logConformalFactor) z) -
      2 * (derivAlongReal (derivAlongReal m.firstFiberWarp) z + derivAlongImag (derivAlongImag m.firstFiberWarp) z) / m.firstFiberWarp z - 2 * (derivAlongReal (derivAlongReal m.secondFiberWarp) z + derivAlongImag (derivAlongImag m.secondFiberWarp) z) / m.secondFiberWarp z -
      2 * (derivAlongReal m.firstFiberWarp z * derivAlongReal m.secondFiberWarp z + derivAlongImag m.firstFiberWarp z * derivAlongImag m.secondFiberWarp z) / m.fiberWarpProduct z) := by
  rw [scalarCurvature_eq_metricFirstDerivs hm hz]
  have hP := (hm.fiberWarps_pos z hz).1
  have hQ := (hm.fiberWarps_pos z hz).2
  have dP := (contDiffAt_firstFiberWarp hm hz).differentiableAt coe_top_ne_zero
  have dQ := (contDiffAt_secondFiberWarp hm hz).differentiableAt coe_top_ne_zero
  have a2 : metricFirstDerivs m 2 z * m.firstFiberWarp z = derivAlongReal m.firstFiberWarp z := fderiv_log_apply_mul_eq dP hP.ne' 1
  have a3 : metricFirstDerivs m 3 z * m.firstFiberWarp z = derivAlongImag m.firstFiberWarp z := fderiv_log_apply_mul_eq dP hP.ne' Complex.I
  have a4 : metricFirstDerivs m 4 z * m.secondFiberWarp z = derivAlongReal m.secondFiberWarp z := fderiv_log_apply_mul_eq dQ hQ.ne' 1
  have a5 : metricFirstDerivs m 5 z * m.secondFiberWarp z = derivAlongImag m.secondFiberWarp z := fderiv_log_apply_mul_eq dQ hQ.ne' Complex.I
  have b2 : fderiv ℝ (metricFirstDerivs m 2) z 1 * m.firstFiberWarp z + metricFirstDerivs m 2 z * derivAlongReal m.firstFiberWarp z = derivAlongReal (derivAlongReal m.firstFiberWarp) z :=
    fderiv_fderiv_log_apply_mul_add_eq hm.isOpen hm.contDiffOn_firstFiberWarp (fun y hy => (hm.fiberWarps_pos y hy).1) hz 1
  have b3 : fderiv ℝ (metricFirstDerivs m 3) z Complex.I * m.firstFiberWarp z + metricFirstDerivs m 3 z * derivAlongImag m.firstFiberWarp z = derivAlongImag (derivAlongImag m.firstFiberWarp) z :=
    fderiv_fderiv_log_apply_mul_add_eq hm.isOpen hm.contDiffOn_firstFiberWarp (fun y hy => (hm.fiberWarps_pos y hy).1) hz Complex.I
  have b4 : fderiv ℝ (metricFirstDerivs m 4) z 1 * m.secondFiberWarp z + metricFirstDerivs m 4 z * derivAlongReal m.secondFiberWarp z = derivAlongReal (derivAlongReal m.secondFiberWarp) z :=
    fderiv_fderiv_log_apply_mul_add_eq hm.isOpen hm.contDiffOn_secondFiberWarp (fun y hy => (hm.fiberWarps_pos y hy).2) hz 1
  have b5 : fderiv ℝ (metricFirstDerivs m 5) z Complex.I * m.secondFiberWarp z + metricFirstDerivs m 5 z * derivAlongImag m.secondFiberWarp z = derivAlongImag (derivAlongImag m.secondFiberWarp) z :=
    fderiv_fderiv_log_apply_mul_add_eq hm.isOpen hm.contDiffOn_secondFiberWarp (fun y hy => (hm.fiberWarps_pos y hy).2) hz Complex.I
  have s0 : fderiv ℝ (metricFirstDerivs m 0) z 1 = derivAlongReal (derivAlongReal m.logConformalFactor) z := rfl
  have s1 : fderiv ℝ (metricFirstDerivs m 1) z Complex.I = derivAlongImag (derivAlongImag m.logConformalFactor) z := rfl
  have hE : Real.exp (-2 * m.logConformalFactor z) = Real.exp (-m.logConformalFactor z) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have eb2 : fderiv ℝ (metricFirstDerivs m 2) z 1 = (derivAlongReal (derivAlongReal m.firstFiberWarp) z - metricFirstDerivs m 2 z * derivAlongReal m.firstFiberWarp z) / m.firstFiberWarp z := by
    rw [← b2]; field_simp; ring
  have eb3 : fderiv ℝ (metricFirstDerivs m 3) z Complex.I = (derivAlongImag (derivAlongImag m.firstFiberWarp) z - metricFirstDerivs m 3 z * derivAlongImag m.firstFiberWarp z) / m.firstFiberWarp z := by
    rw [← b3]; field_simp; ring
  have eb4 : fderiv ℝ (metricFirstDerivs m 4) z 1 = (derivAlongReal (derivAlongReal m.secondFiberWarp) z - metricFirstDerivs m 4 z * derivAlongReal m.secondFiberWarp z) / m.secondFiberWarp z := by
    rw [← b4]; field_simp; ring
  have eb5 : fderiv ℝ (metricFirstDerivs m 5) z Complex.I = (derivAlongImag (derivAlongImag m.secondFiberWarp) z - metricFirstDerivs m 5 z * derivAlongImag m.secondFiberWarp z) / m.secondFiberWarp z := by
    rw [← b5]; field_simp; ring
  have ea2 : metricFirstDerivs m 2 z = derivAlongReal m.firstFiberWarp z / m.firstFiberWarp z := by rw [← a2]; field_simp
  have ea3 : metricFirstDerivs m 3 z = derivAlongImag m.firstFiberWarp z / m.firstFiberWarp z := by rw [← a3]; field_simp
  have ea4 : metricFirstDerivs m 4 z = derivAlongReal m.secondFiberWarp z / m.secondFiberWarp z := by rw [← a4]; field_simp
  have ea5 : metricFirstDerivs m 5 z = derivAlongImag m.secondFiberWarp z / m.secondFiberWarp z := by rw [← a5]; field_simp
  rw [s0, s1, hE, eb2, eb3, eb4, eb5, ea2, ea3, ea4, ea5, WarpedMetric.fiberWarpProduct]
  field_simp
  ring

end WarpedScalarCurvature

open WarpedScalarCurvature in
theorem warpedCurvatureDivergenceFormulas_of_warpedFrameFormulas [Fact WarpedFrameFormulas] : WarpedCurvatureDivergenceFormulas := fun _ _ hm _ hz =>
  ⟨scalarCurvature_eq_derivAlong hm hz, fun w hw => volumeDensity_mul_divergence_eq hm hz w hw⟩

instance instFactWarpedCurvatureDivergenceFormulas [Fact WarpedFrameFormulas] : Fact WarpedCurvatureDivergenceFormulas := ⟨warpedCurvatureDivergenceFormulas_of_warpedFrameFormulas⟩

end MonopoleEquations
