import MonopoleEquations.ExponentialDecay.GaugeAlgebraPairComponents
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace CylinderHigherDerivBounds
open PlanarFieldEquations

def inl : GaugeAlgebra →L[ℝ] GaugeAlgebraPair := orthogonalSumProd (ContinuousLinearMap.id ℝ GaugeAlgebra) 0
def inr : GaugeAlgebra →L[ℝ] GaugeAlgebraPair := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ GaugeAlgebra)
lemma mkPair_eq (x y : GaugeAlgebra) : mkPair x y = inl x + inr y :=
  gaugeAlgebraPair_ext (by rw [map_add]; show x = x + 0; rw [add_zero]) (by rw [map_add]; show y = 0 + y; rw [zero_add])

lemma HasExpBoundedDerivs.hasExpBoundedDerivs_mkPair {U : Set ℂ} (hU : IsOpen U) {a : ℝ} {X Z : ℂ → GaugeAlgebra} (hX : HasExpBoundedDerivs U a X) (hZ : HasExpBoundedDerivs U a Z) :
    HasExpBoundedDerivs U a (fun w => mkPair (X w) (Z w)) := by
  have := (hX.clm_apply hU inl).add hU (hZ.clm_apply hU inr)
  exact this.congr_of_eqOn hU fun w _ => (mkPair_eq _ _).symm

def bilinearScaledMomentMap (t : GaugeFactor 2 2 → ℝ) (k : Fin 3) : MatterSpace →L[ℝ] MatterSpace →L[ℝ] GaugeAlgebra :=
  ContinuousLinearMap.compL ℝ MatterSpace GaugeAlgebra GaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale t) ∘L bifundamentalDoubletFirstRep.polarizedMomentMap k
lemma scaledPolarizedMomentMap_diag_eq (t : GaugeFactor 2 2 → ℝ) (v : MatterSpace) (k : Fin 3) : scaledPolarizedMomentMap t v v k = bilinearScaledMomentMap t k v v := rfl

lemma forall_le_of_add_add_add_le {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a + b + c + d ≤ e) :
    a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem hasExpBoundedDerivs_sourceTerm [Fact FieldEquationsCoordFormulas] [Fact CylinderChartProperties] [Fact ConnectionDecayOnHalfCylinder] [Fact SpinorBoundedOnHalfCylinder] (t₀ t' τ : ℝ) (y : Fin 4 → ℝ)
    (u : ℂ → FieldSpace) (ht₀ : 1 ≤ t₀) (ht' : 2 < t') (hg : AdmissibleExponentsAt τ y) (hs : IsHalfCylinderSolution t₀ t' τ y u) :
    HasExpBoundedDerivs (leftHalfPlane (-1)) (1 / 3) (sourceTerm complexStructure (diagonalMap (InfinitesimalGaugeAlgebra.bracket (torusVector y))) (connectionPairOf u)) := by
  have hτ := hg.mem_unitInterval
  have hκ1 : 2 / 3 ≤ coneExponent τ := by simp only [coneExponent]; linarith [hτ.1]
  have hκ2 : coneExponent τ ≤ 1 := by simp only [coneExponent]; linarith [hτ.2]
  obtain ⟨hCh, hσ⟩ := (Fact.out : CylinderChartProperties).1 τ hτ
  have hm : (cylinderMetric τ).IsSmoothPositiveOn Set.univ := hCh.isSmoothPositiveOn_source
  set U := leftHalfPlane (-1)
  have hU : IsOpen U := isOpen_leftHalfPlane _
  have hUs : U ⊆ leftHalfPlane (1 / 2) := leftHalfPlane_mono (by norm_num)
  have hU0 : ∀ w ∈ U, w.re ≤ 0 := fun w hw => le_of_lt (lt_trans hw (by norm_num))
  have hu : ContDiffOn ℝ ∞ u U := hs.contDiffOn.mono hUs
  obtain ⟨C, -, hCb, -⟩ := hs.exists_expBoundedOnLeftHalfPlane
  have hbb : ContDiffOn ℝ ∞ (fiberPotentials u) U := by
    have : ContDiffOn ℝ ∞ (fun w => (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra) (connectionFirstThirdComponents (u w))) U :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra).contDiff.comp_contDiffOn (connectionFirstThirdComponents.contDiff.comp_contDiffOn hu)
    exact this
  have hbE : HasExpBoundedDerivs U (-(1 / 10)) (connectionPairOf u) :=
    ((HasExpBoundedDerivs.of_expBoundedOnLeftHalfPlane hCb hbb hU0).clm_apply hU (WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra GaugeAlgebra).symm.toContinuousLinearMap)
  have hA1 : HasExpBoundedDerivs U (-(1 / 10)) (firstFiberPotential u) := hbE.clm_apply hU pairFst
  have hA3 : HasExpBoundedDerivs U (-(1 / 10)) (secondFiberPotential u) := hbE.clm_apply hU pairSnd
  obtain ⟨Cp, hCp⟩ := (Fact.out : SpinorBoundedOnHalfCylinder) t₀ t' ht₀ ht' τ y u hg hs
  have hph : HasExpBoundedDerivs U 0 (spinorField u) := HasExpBoundedDerivs.of_expBoundedOnLeftHalfPlane hCp (matterComponent.contDiff.comp_contDiffOn hu) hU0
  obtain ⟨Ca, hCa⟩ := ((Fact.out : ConnectionDecayOnHalfCylinder) t₀ t' ht₀ ht' τ hτ y u hs).1
  have hσs : ContDiff ℝ ∞ (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) :=
    Real.contDiff_exp.comp (contDiffOn_univ.1 hm.contDiffOn_logConformalFactor)
  have hAps : ContDiffOn ℝ ∞ (shiftedPotentialIm τ y u) U := by
    have : ContDiffOn ℝ ∞ (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) • connectionComponentTwo (u w) + torusVector y) U :=
      (hσs.contDiffOn.smul (connectionComponentTwo.contDiff.comp_contDiffOn hu)).add contDiffOn_const
    exact this
  have hAp : HasExpBoundedDerivs U (coneExponent τ) (shiftedPotentialIm τ y u) := HasExpBoundedDerivs.of_expBoundedOnLeftHalfPlane hCa hAps hU0
  have hes : HasExpBoundedDerivs U (coneExponent τ) (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) :=
    (HasExpBoundedDerivs.exp_mul_re (U := U) (coneExponent τ)).congr_of_eqOn hU fun w hw => by
      simp only; rw [hσ w (le_of_lt hw)]
  have hlP : ContDiff ℝ ∞ (logFirstFiberWarp (cylinderMetric τ)) :=
    contDiffOn_univ.1 (hm.contDiffOn_firstFiberWarp.log fun z _ => (hm.fiberWarps_pos z trivial).1.ne')
  have hlQ : ContDiff ℝ ∞ (logSecondFiberWarp (cylinderMetric τ)) :=
    contDiffOn_univ.1 (hm.contDiffOn_secondFiberWarp.log fun z _ => (hm.fiberWarps_pos z trivial).2.ne')
  have hlog := (Fact.out : CylinderChartProperties).2.1
  choose K hK using hlog
  have hKb : ∀ j, ∀ w ∈ U, iteratedFDerivNorm j (derivAlongReal (logFirstFiberWarp (cylinderMetric τ))) w ≤ K j * Real.exp (2 * w.re) ∧
      iteratedFDerivNorm j (derivAlongImag (logFirstFiberWarp (cylinderMetric τ))) w ≤ K j * Real.exp (2 * w.re) ∧ iteratedFDerivNorm j (derivAlongReal (logSecondFiberWarp (cylinderMetric τ))) w ≤ K j * Real.exp (2 * w.re) ∧
      iteratedFDerivNorm j (derivAlongImag (logSecondFiberWarp (cylinderMetric τ))) w ≤ K j * Real.exp (2 * w.re) := fun j w hw =>
    forall_le_of_add_add_add_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hK j τ hτ w (hU0 w hw))
  have hdtP : HasExpBoundedDerivs U 2 (derivAlongReal (logFirstFiberWarp (cylinderMetric τ))) := ⟨contDiffOn_fderiv_apply hU hlP.contDiffOn 1, K, fun j w hw => (hKb j w hw).1⟩
  have hdhP : HasExpBoundedDerivs U 2 (derivAlongImag (logFirstFiberWarp (cylinderMetric τ))) :=
    ⟨contDiffOn_fderiv_apply hU hlP.contDiffOn Complex.I, K, fun j w hw => (hKb j w hw).2.1⟩
  have hdtQ : HasExpBoundedDerivs U 2 (derivAlongReal (logSecondFiberWarp (cylinderMetric τ))) := ⟨contDiffOn_fderiv_apply hU hlQ.contDiffOn 1, K, fun j w hw => (hKb j w hw).2.2.1⟩
  have hdhQ : HasExpBoundedDerivs U 2 (derivAlongImag (logSecondFiberWarp (cylinderMetric τ))) :=
    ⟨contDiffOn_fderiv_apply hU hlQ.contDiffOn Complex.I, K, fun j w hw => (hKb j w hw).2.2.2⟩
  set t := doubletCouplings t₀ t'
  have mo : ∀ {a : ℝ} {f : ℂ → GaugeAlgebra}, 1 / 3 ≤ a → HasExpBoundedDerivs U a f → HasExpBoundedDerivs U (1 / 3) f := fun ha h => h.mono ha hU0
  have hT0 : HasExpBoundedDerivs U (1 / 3) (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) • bilinearScaledMomentMap t 0 (spinorField u w) (spinorField u w)) :=
    mo (by linarith) (hes.smul hU (hph.bilinear_apply hU (bilinearScaledMomentMap t 0) hph))
  have hT2 : HasExpBoundedDerivs U (1 / 3) (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) • bilinearScaledMomentMap t 2 (spinorField u w) (spinorField u w)) :=
    mo (by linarith) (hes.smul hU (hph.bilinear_apply hU (bilinearScaledMomentMap t 2) hph))
  have hPa1 : HasExpBoundedDerivs U (1 / 3) (fun w => derivAlongReal (logFirstFiberWarp (cylinderMetric τ)) w • firstFiberPotential u w) := mo (by norm_num) (hdtP.smul hU hA1)
  have hQa3 : HasExpBoundedDerivs U (1 / 3) (fun w => derivAlongImag (logSecondFiberWarp (cylinderMetric τ)) w • secondFiberPotential u w) := mo (by norm_num) (hdhQ.smul hU hA3)
  have hQa3' : HasExpBoundedDerivs U (1 / 3) (fun w => derivAlongReal (logSecondFiberWarp (cylinderMetric τ)) w • secondFiberPotential u w) := mo (by norm_num) (hdtQ.smul hU hA3)
  have hPa1' : HasExpBoundedDerivs U (1 / 3) (fun w => derivAlongImag (logFirstFiberWarp (cylinderMetric τ)) w • firstFiberPotential u w) := mo (by norm_num) (hdhP.smul hU hA1)
  have hBa3 : HasExpBoundedDerivs U (1 / 3) (fun w => InfinitesimalGaugeAlgebra.bracket (shiftedPotentialIm τ y u w) (secondFiberPotential u w)) := mo (by linarith) (hAp.bilinear_apply hU InfinitesimalGaugeAlgebra.bracket hA3)
  have hBa1 : HasExpBoundedDerivs U (1 / 3) (fun w => InfinitesimalGaugeAlgebra.bracket (shiftedPotentialIm τ y u w) (firstFiberPotential u w)) := mo (by linarith) (hAp.bilinear_apply hU InfinitesimalGaugeAlgebra.bracket hA1)
  have hX := ((hT0.sub hU hPa1).sub hU hQa3).sub hU hBa3
  have hZ := ((hT2.sub hU hQa3').add hU hPa1').add hU hBa1
  refine (hX.hasExpBoundedDerivs_mkPair hU hZ).congr_of_eqOn hU fun w hw => ?_
  have hw' : w ∈ leftHalfPlane (1 / 2) := hUs hw
  have hd : DifferentiableAt ℝ u w := (contDiffAt_of_contDiffOn_of_mem (isOpen_leftHalfPlane _) hs.contDiffOn hw').differentiableAt (by simp)
  obtain ⟨-, h0, -, h2, -⟩ := (Fact.out : FieldEquationsCoordFormulas) (cylinderMetric τ) Set.univ hm t u w (mem_univ _) hd
  have hsol := hs.fieldEquations_eq_zero w hw'
  have hAt := hs.potentialRe_eq_zero w hw'
  have hAh : potentialIm (cylinderMetric τ) u w = shiftedPotentialIm τ y u w - torusVector y := by simp [shiftedPotentialIm]
  have hz0 : (fieldEquations t (cylinderMetric τ) u w).fst 0 = 0 := by rw [hsol]; rfl
  have hz2 : (fieldEquations t (cylinderMetric τ) u w).fst 2 = 0 := by rw [hsol]; rfl
  rw [hz0] at h0
  rw [hz2] at h2
  simp only [curvatureReFirstFiber, curvatureImSecondFiber, curvatureReSecondFiber, curvatureImFirstFiber, adjointCovDerivRe, adjointCovDerivIm, hAt, hAh, map_sub, ContinuousLinearMap.sub_apply, map_zero,
    ContinuousLinearMap.zero_apply, add_zero, scaledPolarizedMomentMap_diag_eq] at h0 h2
  refine gaugeAlgebraPair_ext ?_ ?_
  · rw [pairFst_mkPair, pairFst_sourceTerm_connectionPairOf hd y]
    simp only [twistedDerivAlongImag]
    simp only [smul_zero] at h0
    linear_combination (norm := module) h0
  · rw [pairSnd_mkPair, pairSnd_sourceTerm_connectionPairOf hd y]
    simp only [twistedDerivAlongImag]
    simp only [smul_zero] at h2
    linear_combination (norm := module) h2

end CylinderHigherDerivBounds
end MonopoleEquations
