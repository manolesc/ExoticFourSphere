import MonopoleEquations.RadialAndCylinderGauges.WarpedFrameComplexCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedOrthonormalFrame
open PlanarFieldEquations

variable {m : WarpedMetric} {U : Set ℂ}

theorem differentiableAt_warps_of_isSmoothPositiveOn (hs : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ m.logConformalFactor z ∧ DifferentiableAt ℝ m.firstFiberWarp z ∧ DifferentiableAt ℝ m.secondFiberWarp z :=
  ⟨(hs.contDiffOn_logConformalFactor.contDiffAt (hs.isOpen.mem_nhds hz)).differentiableAt (by simp),
   (hs.contDiffOn_firstFiberWarp.contDiffAt (hs.isOpen.mem_nhds hz)).differentiableAt (by simp),
   (hs.contDiffOn_secondFiberWarp.contDiffAt (hs.isOpen.mem_nhds hz)).differentiableAt (by simp)⟩

theorem fderiv_exp_neg_div_exp_neg {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun z => Real.exp (-g z)) z v / Real.exp (-g z) = -(fderiv ℝ g z v) := by
  have h := (Real.hasDerivAt_exp (-g z)).comp_hasFDerivAt z hg.hasFDerivAt.neg
  rw [show (fun z => Real.exp (-g z)) = Real.exp ∘ (-g) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul]
  field_simp

theorem fderiv_inv_div_inv_eq_neg_fderiv_log {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (hz : 0 < g z) (v : ℂ) :
    fderiv ℝ (fun z => (g z)⁻¹) z v / (g z)⁻¹ = -(fderiv ℝ (fun z => Real.log (g z)) z v) := by
  have h1 := (hasDerivAt_inv hz.ne').comp_hasFDerivAt z hg.hasFDerivAt
  have h2 := (Real.hasDerivAt_log hz.ne').comp_hasFDerivAt z hg.hasFDerivAt
  rw [show (fun z => (g z)⁻¹) = (fun t : ℝ => t⁻¹) ∘ g from rfl, h1.fderiv,
    show (fun z => Real.log (g z)) = Real.log ∘ g from rfl, h2.fderiv]
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  field_simp

def logDerivFrameMatrix (m : WarpedMetric) (z : ℂ) : Fin 4 → Fin 4 → ℝ :=
  ![![-derivAlongReal m.logConformalFactor z, -derivAlongReal (logFirstFiberWarp m) z, -derivAlongReal m.logConformalFactor z, -derivAlongReal (logSecondFiberWarp m) z], ![0, 0, 0, 0],
    ![-derivAlongImag m.logConformalFactor z, -derivAlongImag (logFirstFiberWarp m) z, -derivAlongImag m.logConformalFactor z, -derivAlongImag (logSecondFiberWarp m) z], ![0, 0, 0, 0]]

theorem directionalDeriv_frameScales_div_of_fderiv_div_eq (x : RealFourSpace) (i j : Fin 4) (g ℓ : ℂ → ℝ) (hgj : ∀ y, m.frameScales y j = g y)
    (hg : DifferentiableAt ℝ g (planeComplexCoord x)) (hℓ : ∀ v, fderiv ℝ g (planeComplexCoord x) v / g (planeComplexCoord x) = -(fderiv ℝ ℓ (planeComplexCoord x) v)) :
    m.orthonormalFrame.directionalDeriv i (fun y => m.frameScales (planeComplexCoord y) j) x / m.frameScales (planeComplexCoord x) j =
      m.frameScales (planeComplexCoord x) i * -(fderiv ℝ ℓ (planeComplexCoord x) (planeComplexCoord (EuclideanSpace.single i 1))) := by
  have : (fun y => m.frameScales (planeComplexCoord y) j) = fun y => g (planeComplexCoord y) := funext fun y => hgj _
  rw [this, directionalDeriv_orthonormalFrame_comp_complexCoord m g x hg, hgj, smul_eq_mul, mul_div_assoc, hℓ]

theorem directionalDeriv_frameScales_div_eq_logDerivFrameMatrix (hs : m.IsSmoothPositiveOn U) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) (i j : Fin 4) :
    m.orthonormalFrame.directionalDeriv i (fun y => m.frameScales (planeComplexCoord y) j) x / m.frameScales (planeComplexCoord x) j = Real.exp (-m.logConformalFactor (planeComplexCoord x)) * logDerivFrameMatrix m (planeComplexCoord x) i j := by
  obtain ⟨hσ, hP, hQ⟩ := differentiableAt_warps_of_isSmoothPositiveOn hs hx
  have hpos := hs.fiberWarps_pos _ hx
  have key : ∃ ℓ : ℂ → ℝ, m.orthonormalFrame.directionalDeriv i (fun y => m.frameScales (planeComplexCoord y) j) x / m.frameScales (planeComplexCoord x) j =
      m.frameScales (planeComplexCoord x) i * -(fderiv ℝ ℓ (planeComplexCoord x) (planeComplexCoord (EuclideanSpace.single i 1))) ∧
      ![m.logConformalFactor, logFirstFiberWarp m, m.logConformalFactor, logSecondFiberWarp m] j = ℓ := by
    fin_cases j
    · exact ⟨m.logConformalFactor, directionalDeriv_frameScales_div_of_fderiv_div_eq x _ 0 (fun z => Real.exp (-m.logConformalFactor z)) m.logConformalFactor (fun y => by simp [WarpedMetric.frameScales])
        ((Real.differentiableAt_exp).comp _ hσ.neg) (fderiv_exp_neg_div_exp_neg hσ), rfl⟩
    · exact ⟨logFirstFiberWarp m, directionalDeriv_frameScales_div_of_fderiv_div_eq x _ 1 (fun z => (m.firstFiberWarp z)⁻¹) (logFirstFiberWarp m) (fun y => by simp [WarpedMetric.frameScales])
        (hP.inv hpos.1.ne') (fderiv_inv_div_inv_eq_neg_fderiv_log hP hpos.1), rfl⟩
    · exact ⟨m.logConformalFactor, directionalDeriv_frameScales_div_of_fderiv_div_eq x _ 2 (fun z => Real.exp (-m.logConformalFactor z)) m.logConformalFactor (fun y => by simp [WarpedMetric.frameScales])
        ((Real.differentiableAt_exp).comp _ hσ.neg) (fderiv_exp_neg_div_exp_neg hσ), rfl⟩
    · exact ⟨logSecondFiberWarp m, directionalDeriv_frameScales_div_of_fderiv_div_eq x _ 3 (fun z => (m.secondFiberWarp z)⁻¹) (logSecondFiberWarp m) (fun y => by simp [WarpedMetric.frameScales])
        (hQ.inv hpos.2.ne') (fderiv_inv_div_inv_eq_neg_fderiv_log hQ hpos.2), rfl⟩
  obtain ⟨ℓ, h1, h2⟩ := key
  rw [h1, ← h2]
  fin_cases i <;> fin_cases j <;> simp [complexCoord_single, WarpedMetric.frameScales, logDerivFrameMatrix, derivAlongReal, derivAlongImag]

theorem orthonormalFrame_isSmoothOn (hs : m.IsSmoothPositiveOn U) : m.orthonormalFrame.IsSmoothOn (planeComplexCoord ⁻¹' U) := by
  have hmap : Set.MapsTo planeComplexCoord (planeComplexCoord ⁻¹' U) U := fun y hy => hy
  have hpz : ContDiffOn ℝ ∞ planeComplexCoord (planeComplexCoord ⁻¹' U) := contDiff_complexCoord.contDiffOn
  rw [orthonormalFrame_eq_diagonalFrame]
  refine (Fact.out : DiagonalFrameIdentities).isSmoothOn_diagonalFrame (hs.isOpen.preimage continuous_complexCoord) (fun i => ?_) (fun i y hy => ?_)
  · fin_cases i
    · exact (Real.contDiff_exp.comp_contDiffOn (hs.contDiffOn_logConformalFactor.comp hpz hmap).neg)
    · exact (hs.contDiffOn_firstFiberWarp.comp hpz hmap).inv fun y hy => (hs.fiberWarps_pos _ hy).1.ne'
    · exact (Real.contDiff_exp.comp_contDiffOn (hs.contDiffOn_logConformalFactor.comp hpz hmap).neg)
    · exact (hs.contDiffOn_secondFiberWarp.comp hpz hmap).inv fun y hy => (hs.fiberWarps_pos _ hy).2.ne'
  · have := hs.fiberWarps_pos _ hy
    fin_cases i <;> simp [WarpedMetric.frameScales, Real.exp_ne_zero, this.1.ne', this.2.ne']

theorem volumeDensity_orthonormalFrame (hs : m.IsSmoothPositiveOn U) {x : RealFourSpace} (hx : planeComplexCoord x ∈ U) : m.orthonormalFrame.volumeDensity x = m.volumeDensity (planeComplexCoord x) := by
  have hpos := hs.fiberWarps_pos _ hx
  rw [orthonormalFrame_eq_diagonalFrame, (Fact.out : DiagonalFrameIdentities).volumeDensity_diagonalFrame, Fin.prod_univ_four]
  simp only [WarpedMetric.frameScales, WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [abs_of_pos (by have := hpos.1; have := hpos.2; positivity)]
  rw [show 2 * m.logConformalFactor (planeComplexCoord x) = m.logConformalFactor (planeComplexCoord x) + m.logConformalFactor (planeComplexCoord x) by ring, Real.exp_add, Real.exp_neg]
  field_simp

end WarpedOrthonormalFrame
end MonopoleEquations
