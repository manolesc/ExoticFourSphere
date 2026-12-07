import MonopoleEquations.RadialAndCylinderGauges.WeightedMassDivergenceIdentity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizedOperatorCoercivity
open PlanarFieldEquations

theorem differentiableAt_fst_apply {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) (j : Fin 4) :
    DifferentiableAt ℝ (fun y => (c y).fst j) z :=
  ((piLpProj GaugeAlgebra j).comp (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).differentiableAt.comp z hc

theorem differentiableAt_snd_of_complex {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) :
    DifferentiableAt ℝ (fun y => (c y).snd) z :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp z hc

theorem differentiableAt_linearizedSpinorCurrent {c v : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (fun y => (WithLp.toLp 2 fun i => linearizedSpinorCurrent c v i y : RealFourSpace)) z := by
  rw [differentiableAt_piLp]
  intro i
  show DifferentiableAt ℝ (fun y => linearizedSpinorCurrent c v i y) z
  unfold linearizedSpinorCurrent
  refine DifferentiableAt.inner ℝ ((bifundamentalDoubletFirstRep.symbol i).differentiableAt.comp z (differentiableAt_snd_of_complex hv)) ?_
  refine DifferentiableAt.fun_sum fun k _ => ?_
  exact (bifundamentalDoubletFirstRep.symbol k).differentiableAt.comp z
    ((infinitesimalRepresentation.differentiableAt.comp z (differentiableAt_fst_apply hv k)).clm_apply (differentiableAt_snd_of_complex hc))

theorem contDiffOn_liftedPotential_liftedSpinor {U : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (hpz : ContDiff ℝ ∞ planeComplexCoord) :
    ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' U) ∧ ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' U) := by
  have h := hc.comp hpz.contDiffOn (Set.mapsTo_preimage planeComplexCoord U)
  exact ⟨(orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h, (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h⟩

theorem deformationFirstOrderPart_crossTerm_eq [Fact WarpedFrameFormulas] [Fact WarpedCurvatureDivergenceFormulas] (t₀ t' : ℝ) (h₀ : 0 < t₀) (h' : 0 < t') (m : WarpedMetric) (U : Set ℂ)
    (hm : m.IsSmoothPositiveOn U) (c v : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) (z : ℂ) (hz : z ∈ U) :
    |2 * deformationWeightedInner (doubletCouplings t₀ t') (deformationFirstOrderPart m c v z) (deformationMassPart (doubletCouplings t₀ t') (spinorField c z) (v z)) * m.volumeDensity z -
      4 * (derivAlongReal (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * linearizedSpinorCurrent c v 0 y) z + derivAlongImag (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * linearizedSpinorCurrent c v 2 y) z)|
      ≤ 4 * symbolNormErrorConst * ‖spinorCovariantDeriv m c (spinorField c) z‖ * ‖v z‖ ^ 2 * m.volumeDensity z := by
  obtain ⟨he, hpl, hpz, -⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  have hU' : IsOpen (planeComplexCoord ⁻¹' U) := he.isOpen
  have hx : complexEmbedding z ∈ planeComplexCoord ⁻¹' U := by simp [Set.mem_preimage, hpl z, hz]
  have hn := hU'.mem_nhds hx
  obtain ⟨hA, hΦ⟩ := contDiffOn_liftedPotential_liftedSpinor hc hpz
  obtain ⟨ha, hφ⟩ := contDiffOn_liftedPotential_liftedSpinor hv hpz
  have dd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F},
      ContDiffOn ℝ ∞ f (planeComplexCoord ⁻¹' U) → DifferentiableAt ℝ f (complexEmbedding z) :=
    fun h => (h.contDiffAt hn).differentiableAt (by simp)
  have hE := weightedInner_massPart_sub_divergence_eq he hA hx (dd ha) (dd hΦ) (dd hφ) (doubletCouplings t₀ t') (doubletCouplings_ne_zero h₀ h') (v z)
    (by simp [liftedPotential, hpl z]) (by simp [liftedSpinor, hpl z])
  have hzn := hm.isOpen.mem_nhds hz
  have hcd : DifferentiableAt ℝ c z := (hc.contDiffAt hzn).differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ v z := (hv.contDiffAt hzn).differentiableAt (by simp)
  have hW := ((Fact.out : WarpedCurvatureDivergenceFormulas) m U hm z hz).2 _ (differentiableAt_linearizedSpinorCurrent hcd hvd)
  have hΦz : liftedSpinor c (complexEmbedding z) = spinorField c z := by simp [liftedSpinor, spinorField, hpl z]
  rw [hΦz] at hE
  have hvol : 0 ≤ m.volumeDensity z := by
    obtain ⟨h1, h2⟩ := hm.fiberWarps_pos z hz
    unfold WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct; exact mul_nonneg (Real.exp_pos _).le (mul_pos h1 h2).le
  have hLP : deformationFirstOrderPart m c v z = WithLp.toLp 2 (codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (complexEmbedding z),
      bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor v) (complexEmbedding z)) := rfl
  have hnab : spinorCovariantDeriv m c (spinorField c) z = covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z) := rfl
  rw [hLP, ← hW, hnab]
  have key : 2 * deformationWeightedInner (doubletCouplings t₀ t') (WithLp.toLp 2 (codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (complexEmbedding z),
      bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor v) (complexEmbedding z))) (deformationMassPart (doubletCouplings t₀ t') (spinorField c z) (v z)) * m.volumeDensity z -
      4 * (m.volumeDensity z * divergence m.orthonormalFrame 0 (fun x => (WithLp.toLp 2 fun i => linearizedSpinorCurrent c v i (planeComplexCoord x) : RealFourSpace)) (complexEmbedding z)) =
      m.volumeDensity z * (-4 * ⟪(v z).snd, ∑ j, bifundamentalDoubletFirstRep.adjointSymbol j (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation ((v z).fst i)
        (covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z) j)))⟫) := by
    rw [show (fun x => (WithLp.toLp 2 fun i => linearizedSpinorCurrent c v i (planeComplexCoord x) : RealFourSpace)) = (fun y => WithLp.toLp 2 fun i =>
      ⟪bifundamentalDoubletFirstRep.symbol i (liftedSpinor v y), ∑ k, bifundamentalDoubletFirstRep.symbol k (infinitesimalRepresentation (liftedPotential v y k) (liftedSpinor c y))⟫) from rfl]
    linear_combination (m.volumeDensity z) * hE
  rw [key, abs_mul, abs_of_nonneg hvol, abs_mul]
  have hb := symbolNormError_le (v z) (covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z))
  have : |(-4 : ℝ)| = 4 := by norm_num
  rw [this]
  nlinarith [hb, hvol]

end LinearizedOperatorCoercivity
end MonopoleEquations
