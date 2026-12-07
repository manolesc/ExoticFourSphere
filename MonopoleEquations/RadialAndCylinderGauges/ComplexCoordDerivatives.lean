import MonopoleEquations.RadialAndCylinderGauges.CovariantDerivativeComponents
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LinearizedEquationsComplexCoords
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem derivAlongReal_smul {φ : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hf : DifferentiableAt ℝ f z) : derivAlongReal (fun y => φ y • f y) z = φ z • derivAlongReal f z + derivAlongReal φ z • f z := by
  unfold derivAlongReal; rw [show (fun y => φ y • f y) = φ • f from rfl, fderiv_smul hφ hf]; simp

theorem derivAlongImag_smul {φ : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hf : DifferentiableAt ℝ f z) : derivAlongImag (fun y => φ y • f y) z = φ z • derivAlongImag f z + derivAlongImag φ z • f z := by
  unfold derivAlongImag; rw [show (fun y => φ y • f y) = φ • f from rfl, fderiv_smul hφ hf]; simp

theorem derivAlongReal_exp {φ : ℂ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    derivAlongReal (fun y => Real.exp (φ y)) z = Real.exp (φ z) * derivAlongReal φ z := by
  unfold derivAlongReal; rw [fderiv_exp hφ]; simp

theorem derivAlongImag_exp {φ : ℂ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    derivAlongImag (fun y => Real.exp (φ y)) z = Real.exp (φ z) * derivAlongImag φ z := by
  unfold derivAlongImag; rw [fderiv_exp hφ]; simp

theorem differentiableAt_of_isSmoothPositiveOn {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ m.logConformalFactor z ∧ DifferentiableAt ℝ m.firstFiberWarp z ∧ DifferentiableAt ℝ m.secondFiberWarp z := by
  have hn := hm.isOpen.mem_nhds hz
  exact ⟨(hm.contDiffOn_logConformalFactor.contDiffAt hn).differentiableAt (by simp), (hm.contDiffOn_firstFiberWarp.contDiffAt hn).differentiableAt (by simp),
    (hm.contDiffOn_secondFiberWarp.contDiffAt hn).differentiableAt (by simp)⟩

theorem differentiableAt_fst_apply {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) (j : Fin 4) :
    DifferentiableAt ℝ (fun y => (c y).fst j) z :=
  ((piLpProj GaugeAlgebra j).comp (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).differentiableAt.comp z hc

theorem differentiableAt_snd_of_complex {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) :
    DifferentiableAt ℝ (fun y => (c y).snd) z :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp z hc

theorem derivAlong_potentialRe_potentialIm {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) {c : ℂ → FieldSpace}
    (hc : DifferentiableAt ℝ c z) :
    derivAlongReal (potentialRe m c) z = Real.exp (m.logConformalFactor z) • derivAlongReal (fun y => (c y).fst 0) z + (Real.exp (m.logConformalFactor z) * derivAlongReal m.logConformalFactor z) • (c z).fst 0 ∧
    derivAlongImag (potentialRe m c) z = Real.exp (m.logConformalFactor z) • derivAlongImag (fun y => (c y).fst 0) z + (Real.exp (m.logConformalFactor z) * derivAlongImag m.logConformalFactor z) • (c z).fst 0 ∧
    derivAlongReal (potentialIm m c) z = Real.exp (m.logConformalFactor z) • derivAlongReal (fun y => (c y).fst 2) z + (Real.exp (m.logConformalFactor z) * derivAlongReal m.logConformalFactor z) • (c z).fst 2 ∧
    derivAlongImag (potentialIm m c) z = Real.exp (m.logConformalFactor z) • derivAlongImag (fun y => (c y).fst 2) z + (Real.exp (m.logConformalFactor z) * derivAlongImag m.logConformalFactor z) • (c z).fst 2 := by
  have h := (differentiableAt_of_isSmoothPositiveOn hm hz).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · show derivAlongReal (fun y => Real.exp (m.logConformalFactor y) • (c y).fst 0) z = _
    rw [derivAlongReal_smul h.exp (differentiableAt_fst_apply hc 0), derivAlongReal_exp h]
  · show derivAlongImag (fun y => Real.exp (m.logConformalFactor y) • (c y).fst 0) z = _
    rw [derivAlongImag_smul h.exp (differentiableAt_fst_apply hc 0), derivAlongImag_exp h]
  · show derivAlongReal (fun y => Real.exp (m.logConformalFactor y) • (c y).fst 2) z = _
    rw [derivAlongReal_smul h.exp (differentiableAt_fst_apply hc 2), derivAlongReal_exp h]
  · show derivAlongImag (fun y => Real.exp (m.logConformalFactor y) • (c y).fst 2) z = _
    rw [derivAlongImag_smul h.exp (differentiableAt_fst_apply hc 2), derivAlongImag_exp h]

theorem differentiableAt_complexCoord (x : RealFourSpace) : DifferentiableAt ℝ planeComplexCoord x := by
  have h : planeComplexCoord = ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).prod (EuclideanSpace.proj (2 : Fin 4)))) := by
    funext y; rfl
  rw [h]; exact ContinuousLinearMap.differentiableAt _

theorem differentiableAt_liftedPotential {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) :
    DifferentiableAt ℝ (liftedPotential c) (complexEmbedding z) := by
  have : DifferentiableAt ℝ c (planeComplexCoord (complexEmbedding z)) := by rw [complexCoord_complexEmbedding]; exact hc
  exact (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp _ (this.comp _ (differentiableAt_complexCoord _))

theorem differentiableAt_liftedSpinor {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) :
    DifferentiableAt ℝ (liftedSpinor c) (complexEmbedding z) := by
  have : DifferentiableAt ℝ c (planeComplexCoord (complexEmbedding z)) := by rw [complexCoord_complexEmbedding]; exact hc
  exact (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp _ (this.comp _ (differentiableAt_complexCoord _))

theorem orthonormalFrame_directionalDeriv_comp_complexCoord [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) (f : ℂ → A)
    (hf : DifferentiableAt ℝ f z) :
    m.orthonormalFrame.directionalDeriv 0 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = Real.exp (-m.logConformalFactor z) • derivAlongReal f z ∧ m.orthonormalFrame.directionalDeriv 1 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = 0 ∧
    m.orthonormalFrame.directionalDeriv 2 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = Real.exp (-m.logConformalFactor z) • derivAlongImag f z ∧ m.orthonormalFrame.directionalDeriv 3 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = 0 := by
  obtain ⟨-, hpl, -, hx⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  have h := (hx (complexEmbedding z) (by rw [hpl]; exact hz)).2.2.1 A f (by rw [hpl]; exact hf)
  simpa only [hpl] using h

theorem orthonormalFrame_structureCoeff_complexEmbedding [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) (i j k : Fin 4) :
    m.orthonormalFrame.structureCoeff i j k (complexEmbedding z) = Real.exp (-m.logConformalFactor z) *
    (![![![0, 0, 0, 0], ![0, -derivAlongReal (logFirstFiberWarp m) z, 0, 0], ![derivAlongImag m.logConformalFactor z, 0, -derivAlongReal m.logConformalFactor z, 0], ![0, 0, 0, -derivAlongReal (logSecondFiberWarp m) z]],
      ![![0, derivAlongReal (logFirstFiberWarp m) z, 0, 0], ![0, 0, 0, 0], ![0, derivAlongImag (logFirstFiberWarp m) z, 0, 0], ![0, 0, 0, 0]],
      ![![-derivAlongImag m.logConformalFactor z, 0, derivAlongReal m.logConformalFactor z, 0], ![0, -derivAlongImag (logFirstFiberWarp m) z, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -derivAlongImag (logSecondFiberWarp m) z]],
      ![![0, 0, 0, derivAlongReal (logSecondFiberWarp m) z], ![0, 0, 0, 0], ![0, 0, 0, derivAlongImag (logSecondFiberWarp m) z], ![0, 0, 0, 0]]] i j k : ℝ) := by
  obtain ⟨-, hpl, -, hx⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  have h := (hx (complexEmbedding z) (by rw [hpl]; exact hz)).2.2.2.1 i j k
  simpa only [hpl] using h

theorem covariantDerivAlong_liftedPotential_apply {m : WarpedMetric} {z : ℂ} {c v : ℂ → FieldSpace} (hv : DifferentiableAt ℝ v z) (i j : Fin 4) :
    covariantDerivAlong m.orthonormalFrame ((adjointConnection (liftedPotential c)).cotangentTensor m.orthonormalFrame) i (liftedPotential v) (complexEmbedding z) j =
      m.orthonormalFrame.directionalDeriv i (fun y => (v (planeComplexCoord y)).fst j) (complexEmbedding z) + InfinitesimalGaugeAlgebra.bracket ((c z).fst i) ((v z).fst j) -
        ∑ k, m.orthonormalFrame.connectionCoeff i j k (complexEmbedding z) • (v z).fst k := by
  rw [covariantDerivAlong_cotangentTensor_apply (differentiableAt_liftedPotential hv)]
  simp only [covariantDerivAlong, adjointConnection, liftedPotential, complexCoord_complexEmbedding]

end LinearizedEquationsComplexCoords
end MonopoleEquations
