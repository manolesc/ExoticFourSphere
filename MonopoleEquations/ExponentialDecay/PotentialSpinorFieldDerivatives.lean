import MonopoleEquations.ExponentialDecay.PotentialSpinorCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations.PotentialSpinorCoordinates
open PlanarFieldEquations

theorem mkPotentialSpinor_sub (x y x' y' : GaugeAlgebra) (v v' : MatterSpace) : mkPotentialSpinor x y v - mkPotentialSpinor x' y' v' = mkPotentialSpinor (x - x') (y - y') (v - v') := rfl

def firstFiberPotentialCLM : FieldSpace →L[ℝ] GaugeAlgebra := PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) 1 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace
def secondFiberPotentialCLM : FieldSpace →L[ℝ] GaugeAlgebra := PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) 3 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace
def matterFieldCLM : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace
def fiberPotentialMatterCLM : FieldSpace →L[ℝ] PotentialSpinorSpace := prodPotentialSpinorCLM firstFiberPotentialCLM secondFiberPotentialCLM matterFieldCLM

theorem fderiv_clm_comp_apply {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (L : FieldSpace →L[ℝ] X) {c : ℂ → FieldSpace} {z : ℂ}
    (hc : DifferentiableAt ℝ c z) (v : ℂ) : fderiv ℝ (fun x => L (c x)) z v = L (fderiv ℝ c z v) := by
  have := (L.hasFDerivAt.comp z hc.hasFDerivAt).fderiv
  have e : (fun x => L (c x)) = ⇑L ∘ c := rfl
  rw [e, this]; rfl

theorem fderiv_potentialSpinorField {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) (v : ℂ) :
    fderiv ℝ (potentialSpinorField c) z v = mkPotentialSpinor (fderiv ℝ (firstFiberPotential c) z v) (fderiv ℝ (secondFiberPotential c) z v) (fderiv ℝ (spinorField c) z v) := by
  have e1 : potentialSpinorField c = fun x => fiberPotentialMatterCLM (c x) := rfl
  have e2 : firstFiberPotential c = fun x => firstFiberPotentialCLM (c x) := rfl
  have e3 : secondFiberPotential c = fun x => secondFiberPotentialCLM (c x) := rfl
  have e4 : spinorField c = fun x => matterFieldCLM (c x) := rfl
  rw [e1, e2, e3, e4, fderiv_clm_comp_apply _ hc, fderiv_clm_comp_apply _ hc, fderiv_clm_comp_apply _ hc, fderiv_clm_comp_apply _ hc]; rfl

theorem fieldEquations_eq_eval_of_perturbedEquations_eq_zero {t : GaugeFactor 2 2 → ℝ} {m : WarpedMetric} {e : ℂ → BoundedPolynomialMap} {c : ℂ → FieldSpace} {z : ℂ} (hs : perturbedEquations t m e c z = 0) :
    fieldEquations t m c z = (e z).eval (spinorField c z) := sub_eq_zero.1 hs

theorem exp_sq_eq_exp_two_mul (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [sq, ← Real.exp_add]; ring_nf

theorem curvatureReIm_eq_lowerOrderCurvatureTerm (hE : FieldEquationsCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) {e : ℂ → BoundedPolynomialMap}
    {c : ℂ → FieldSpace} {z : ℂ} (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hs : perturbedEquations t m e c z = 0) :
    curvatureReIm m c z = lowerOrderCurvatureTerm t (coefficientField m e z, potentialSpinorField c z) := by
  have h := (hE m U hm t c z hz hc).2.2.1
  rw [fieldEquations_eq_eval_of_perturbedEquations_eq_zero hs] at h
  have h' := eq_sub_of_add_eq h.symm
  rw [h']
  simp only [lowerOrderCurvatureTerm, coefficientField, metricCoefficients, potentialSpinorField, mkPotentialSpinor_fst_fst, mkPotentialSpinor_fst_snd, mkPotentialSpinor_snd, exp_sq_eq_exp_two_mul]
  simp only [smul_sub, smul_add]; abel

theorem derivAlong_logConformalWarpProduct {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) {z : ℂ} (hz : z ∈ U) :
    derivAlongReal (logConformalWarpProduct m) z = derivAlongReal m.logConformalFactor z + derivAlongReal (logFirstFiberWarp m) z + derivAlongReal (logSecondFiberWarp m) z ∧ derivAlongImag (logConformalWarpProduct m) z = derivAlongImag m.logConformalFactor z + derivAlongImag (logFirstFiberWarp m) z + derivAlongImag (logSecondFiberWarp m) z := by
  have hn : U ∈ 𝓝 z := hm.isOpen.mem_nhds hz
  have d1 : DifferentiableAt ℝ m.logConformalFactor z :=
    (hm.contDiffOn_logConformalFactor.differentiableOn (by simp)).differentiableAt hn
  have dP : DifferentiableAt ℝ m.firstFiberWarp z := (hm.contDiffOn_firstFiberWarp.differentiableOn (by simp)).differentiableAt hn
  have dQ : DifferentiableAt ℝ m.secondFiberWarp z := (hm.contDiffOn_secondFiberWarp.differentiableOn (by simp)).differentiableAt hn
  have d2 : DifferentiableAt ℝ (logFirstFiberWarp m) z := dP.log (hm.fiberWarps_pos z hz).1.ne'
  have d3 : DifferentiableAt ℝ (logSecondFiberWarp m) z := dQ.log (hm.fiberWarps_pos z hz).2.ne'
  have ev : logConformalWarpProduct m =ᶠ[𝓝 z] fun y => m.logConformalFactor y + logFirstFiberWarp m y + logSecondFiberWarp m y := by
    filter_upwards [hn] with y hy
    simp only [logConformalWarpProduct, logFirstFiberWarp, logSecondFiberWarp, WarpedMetric.fiberWarpProduct]
    rw [Real.log_mul (hm.fiberWarps_pos y hy).1.ne' (hm.fiberWarps_pos y hy).2.ne']; ring
  have hf : fderiv ℝ (logConformalWarpProduct m) z = fderiv ℝ m.logConformalFactor z + fderiv ℝ (logFirstFiberWarp m) z + fderiv ℝ (logSecondFiberWarp m) z := by
    rw [ev.fderiv_eq]; exact ((d1.hasFDerivAt.add d2.hasFDerivAt).add d3.hasFDerivAt).fderiv
  refine ⟨?_, ?_⟩ <;> simp only [derivAlongReal, derivAlongImag, hf, ContinuousLinearMap.add_apply]

theorem dbar_potentialSpinorField_eq (hE : FieldEquationsCoordFormulas) {m : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (t : GaugeFactor 2 2 → ℝ) {e : ℂ → BoundedPolynomialMap}
    {c : ℂ → FieldSpace} {z : ℂ} (hz : z ∈ U) (hc : DifferentiableAt ℝ c z) (hs : perturbedEquations t m e c z = 0) :
    dbar complexStructure (potentialSpinorField c) z = firstCouplingBilinear (potentialRe m c z) (potentialSpinorField c z) + secondCouplingBilinear (potentialIm m c z) (potentialSpinorField c z) + lowerOrderSystemTerm t (coefficientField m e z, potentialSpinorField c z) := by
  obtain ⟨h1, h2, -, h4, -⟩ := hE m U hm t c z hz hc
  rw [fieldEquations_eq_eval_of_perturbedEquations_eq_zero hs] at h1 h2 h4
  obtain ⟨l1, l2⟩ := derivAlong_logConformalWarpProduct hm hz
  simp only [dbar, derivAlongReal, derivAlongImag, fderiv_potentialSpinorField hc, complexStructure_apply, mkPotentialSpinor_fst_fst, mkPotentialSpinor_fst_snd, mkPotentialSpinor_snd, firstCouplingBilinear_apply, secondCouplingBilinear_apply, potentialSpinorField, lowerOrderSystemTerm, coefficientField, metricCoefficients,
    mkPotentialSpinor_add, mkPotentialSpinor_sub]
  simp only [curvatureReFirstFiber, curvatureImSecondFiber, curvatureReSecondFiber, curvatureImFirstFiber, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag] at h2 h4
  simp only [derivAlongReal, derivAlongImag] at l1 l2
  congr 1
  · rw [smul_add, h2]; abel
  · rw [smul_add, h4]; abel
  · rw [h1]; simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, derivAlongReal, derivAlongImag, map_add, l1, l2]; abel

end MonopoleEquations.PotentialSpinorCoordinates
