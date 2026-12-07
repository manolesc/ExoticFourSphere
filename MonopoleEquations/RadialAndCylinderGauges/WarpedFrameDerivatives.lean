import MonopoleEquations.RadialAndCylinderGauges.CovariantDerivativeComponents
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedFieldEquations
open PlanarFieldEquations

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by simp [planeComplexCoord, complexEmbedding]

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem derivAlongReal_smul {g : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) :
    derivAlongReal (fun y => g y • f y) z = g z • derivAlongReal f z + derivAlongReal g z • f z := by
  unfold derivAlongReal; rw [show fderiv ℝ (fun y => g y • f y) z = _ from (hg.hasFDerivAt.smul hf.hasFDerivAt).fderiv]; simp

theorem derivAlongImag_smul {g : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) :
    derivAlongImag (fun y => g y • f y) z = g z • derivAlongImag f z + derivAlongImag g z • f z := by
  unfold derivAlongImag; rw [show fderiv ℝ (fun y => g y • f y) z = _ from (hg.hasFDerivAt.smul hf.hasFDerivAt).fderiv]; simp

theorem derivAlongReal_exp {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    derivAlongReal (fun y => Real.exp (g y)) z = Real.exp (g z) * derivAlongReal g z := by
  unfold derivAlongReal; rw [hg.hasFDerivAt.exp.fderiv]; simp

theorem derivAlongImag_exp {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    derivAlongImag (fun y => Real.exp (g y)) z = Real.exp (g z) * derivAlongImag g z := by
  unfold derivAlongImag; rw [hg.hasFDerivAt.exp.fderiv]; simp
end

theorem differentiableAt_fst_apply (c : ℂ → FieldSpace) {z : ℂ} (hc : DifferentiableAt ℝ c z) (j : Fin 4) :
    DifferentiableAt ℝ (fun w => (c w).fst j) z :=
  ((piLpProj GaugeAlgebra j ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt).comp z hc

theorem differentiableAt_fieldSnd_comp (c : ℂ → FieldSpace) {z : ℂ} (hc : DifferentiableAt ℝ c z) :
    DifferentiableAt ℝ (fun w => (c w).snd) z :=
  ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt).comp z hc

section
variable {m : WarpedMetric} {U : Set ℂ} {z : ℂ}

theorem differentiableAt_of_contDiffOn_of_isOpen {g : ℂ → ℝ} (hg : ContDiffOn ℝ ∞ g U) (ho : IsOpen U) (hz : z ∈ U) :
    DifferentiableAt ℝ g z :=
  (hg.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)

variable [Fact WarpedFrameFormulas] (hm : m.IsSmoothPositiveOn U) (hz : z ∈ U)
include hm hz

theorem orthonormalFrame_directionalDeriv_comp_complexCoord {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (hf : DifferentiableAt ℝ f z) :
    m.orthonormalFrame.directionalDeriv 0 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = Real.exp (-m.logConformalFactor z) • derivAlongReal f z ∧
    m.orthonormalFrame.directionalDeriv 1 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = 0 ∧
    m.orthonormalFrame.directionalDeriv 2 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = Real.exp (-m.logConformalFactor z) • derivAlongImag f z ∧
    m.orthonormalFrame.directionalDeriv 3 (fun y => f (planeComplexCoord y)) (complexEmbedding z) = 0 := by
  have h := ((Fact.out : WarpedFrameFormulas) m U hm).2.2.2 (complexEmbedding z) (by rw [complexCoord_complexEmbedding]; exact hz)
  have := h.2.2.1 A f (by rw [complexCoord_complexEmbedding]; exact hf)
  simpa only [complexCoord_complexEmbedding] using this

theorem orthonormalFrame_structureCoeff_complexEmbedding (i j k : Fin 4) : m.orthonormalFrame.structureCoeff i j k (complexEmbedding z) = Real.exp (-m.logConformalFactor z) *
    (![![![0, 0, 0, 0], ![0, -derivAlongReal (logFirstFiberWarp m) z, 0, 0], ![derivAlongImag m.logConformalFactor z, 0, -derivAlongReal m.logConformalFactor z, 0], ![0, 0, 0, -derivAlongReal (logSecondFiberWarp m) z]],
      ![![0, derivAlongReal (logFirstFiberWarp m) z, 0, 0], ![0, 0, 0, 0], ![0, derivAlongImag (logFirstFiberWarp m) z, 0, 0], ![0, 0, 0, 0]],
      ![![-derivAlongImag m.logConformalFactor z, 0, derivAlongReal m.logConformalFactor z, 0], ![0, -derivAlongImag (logFirstFiberWarp m) z, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -derivAlongImag (logSecondFiberWarp m) z]],
      ![![0, 0, 0, derivAlongReal (logSecondFiberWarp m) z], ![0, 0, 0, 0], ![0, 0, 0, derivAlongImag (logSecondFiberWarp m) z], ![0, 0, 0, 0]]] i j k : ℝ) := by
  have h := ((Fact.out : WarpedFrameFormulas) m U hm).2.2.2 (complexEmbedding z) (by rw [complexCoord_complexEmbedding]; exact hz)
  have := h.2.2.2.1 i j k
  simpa only [complexCoord_complexEmbedding] using this

theorem orthonormalFrame_selfDualConnectionForm_complexEmbedding (i : Fin 4) : m.orthonormalFrame.selfDualConnectionForm (complexEmbedding z) i = (Real.exp (-m.logConformalFactor z) / 2) •
    ![-derivAlongImag m.logConformalFactor z • imaginaryUnits 1, derivAlongReal (logFirstFiberWarp m) z • imaginaryUnits 0 - derivAlongImag (logFirstFiberWarp m) z • imaginaryUnits 2, derivAlongReal m.logConformalFactor z • imaginaryUnits 1,
      derivAlongImag (logSecondFiberWarp m) z • imaginaryUnits 0 + derivAlongReal (logSecondFiberWarp m) z • imaginaryUnits 2] i := by
  have h := ((Fact.out : WarpedFrameFormulas) m U hm).2.2.2 (complexEmbedding z) (by rw [complexCoord_complexEmbedding]; exact hz)
  have := h.2.2.2.2 i
  simpa only [complexCoord_complexEmbedding] using this
end

end WarpedFieldEquations
end MonopoleEquations
