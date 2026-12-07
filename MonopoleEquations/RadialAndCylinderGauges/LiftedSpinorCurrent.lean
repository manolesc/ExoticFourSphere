import MonopoleEquations.RadialAndCylinderGauges.SumOfSquaresFieldEquations
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SpinorCurrentSumOfSquares
open PlanarFieldEquations

def liftedSpinorCurrent (m : WarpedMetric) (c : ℂ → FieldSpace) (y : RealFourSpace) : RealFourSpace := WithLp.toLp 2 fun i =>
  ⟪bifundamentalDoubletFirstRep.symbol i (liftedSpinor c y), bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c) y⟫ -
    ⟪liftedSpinor c y, covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) y i⟫

def baseSpinorCurrent (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : RealFourSpace := WithLp.toLp 2 fun j => spinorCurrent t m c j z

theorem divergence_sub {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
    {f g : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    divergence e Γ (fun y => f y - g y) x = divergence e Γ f x - divergence e Γ g x := by
  simp only [divergence, covariantDeriv]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (covariantDerivAlong e (Γ.cotangentTensor e) i (fun y => f y - g y) x) i = (covariantDerivAlong e (Γ.cotangentTensor e) i f x) i - (covariantDerivAlong e (Γ.cotangentTensor e) i g x) i
  rw [covariantDerivAlong_sub hf hg]; rfl

theorem contDiff_complexEmbedding : ContDiff ℝ ∞ complexEmbedding := by
  rw [← contDiffOn_univ]
  refine contDiffOn_toLp fun j => ?_
  fin_cases j <;> simp <;> first | exact contDiffOn_const |
    exact Complex.reCLM.contDiff.contDiffOn | exact Complex.imCLM.contDiff.contDiffOn

section
variable [Fact WarpedFrameFormulas] {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn U) (hc : ContDiffOn ℝ ∞ c U)
include hm hc

theorem orthonormalFrame_isSmoothOn_and_lifted_contDiffOn : m.orthonormalFrame.IsSmoothOn (planeComplexCoord ⁻¹' U) ∧ ContDiffOn ℝ ∞ (liftedPotential c) (planeComplexCoord ⁻¹' U) ∧
    ContDiffOn ℝ ∞ (liftedSpinor c) (planeComplexCoord ⁻¹' U) := by
  obtain ⟨hwf, -, hpz, -⟩ := (Fact.out : WarpedFrameFormulas) m U hm
  have hc4 : ContDiffOn ℝ ∞ (fun x => c (planeComplexCoord x)) (planeComplexCoord ⁻¹' U) := hc.comp hpz.contDiffOn fun x hx => hx
  exact ⟨hwf, (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc4, (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc4⟩

theorem contDiffOn_liftedSpinorCurrent : ContDiffOn ℝ ∞ (liftedSpinorCurrent m c) (planeComplexCoord ⁻¹' U) := by
  obtain ⟨hwf, hA, hΦ⟩ := orthonormalFrame_isSmoothOn_and_lifted_contDiffOn hm hc
  have hP := ((Fact.out : GaugeConnectionIdentities).connections_isMetricOn QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary hwf hA).2.1
  have hD : ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c)) (planeComplexCoord ⁻¹' U) :=
    contDiffOn_firstOrderOperator_of_frame hwf hP.contDiffOn hΦ _
  have hcov := contDiffOn_covariantDeriv hwf hP.contDiffOn hΦ
  refine contDiffOn_toLp fun i => ?_
  exact (((bifundamentalDoubletFirstRep.symbol i).contDiff.comp_contDiffOn hΦ).inner ℝ hD).sub
    (hΦ.inner ℝ (contDiffOn_piLp_iff.1 hcov i))

theorem divergence_liftedSpinorCurrent_eq {x : RealFourSpace} (hx : x ∈ planeComplexCoord ⁻¹' U) :
    divergence m.orthonormalFrame (0 : Connection ℝ) (liftedSpinorCurrent m c) x = ‖bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c) x‖ ^ 2 -
      ‖covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) x‖ ^ 2 - m.orthonormalFrame.scalarCurvature x / 4 * ‖liftedSpinor c x‖ ^ 2 -
      ∑ a, ⟪selfDualFieldStrength m.orthonormalFrame (liftedPotential c) x a, bifundamentalDoubletFirstRep.polarizedMomentMap a (liftedSpinor c x) (liftedSpinor c x)⟫ := by
  obtain ⟨hwf, hA, hΦ⟩ := orthonormalFrame_isSmoothOn_and_lifted_contDiffOn hm hc
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  obtain ⟨-, hP, hM⟩ := (Fact.out : GaugeConnectionIdentities).connections_isMetricOn hV hwf hA
  have hDT := (Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol m.orthonormalFrame (planeComplexCoord ⁻¹' U) (liftedPotential c) hV
  have ho : IsOpen (planeComplexCoord ⁻¹' U) := hwf.isOpen
  have hD : ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c)) (planeComplexCoord ⁻¹' U) :=
    contDiffOn_firstOrderOperator_of_frame hwf hP.contDiffOn hΦ _
  have hcov := contDiffOn_covariantDeriv hwf hP.contDiffOn hΦ
  have da : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W},
      ContDiffOn ℝ ∞ f (planeComplexCoord ⁻¹' U) → DifferentiableAt ℝ f x := fun hf =>
    (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hf1 : ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 fun i =>
      ⟪bifundamentalDoubletFirstRep.symbol i (liftedSpinor c y), bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c) y⟫ : RealFourSpace)) (planeComplexCoord ⁻¹' U) :=
    contDiffOn_toLp fun i => ((bifundamentalDoubletFirstRep.symbol i).contDiff.comp_contDiffOn hΦ).inner ℝ hD
  have hf2 : ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 fun i =>
      ⟪liftedSpinor c y, covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) y i⟫ : RealFourSpace)) (planeComplexCoord ⁻¹' U) :=
    contDiffOn_toLp fun i => hΦ.inner ℝ (contDiffOn_piLp_iff.1 hcov i)
  have hJ : liftedSpinorCurrent m c = fun y => (WithLp.toLp 2 fun i =>
      ⟪bifundamentalDoubletFirstRep.symbol i (liftedSpinor c y), bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c) y⟫ : RealFourSpace) - WithLp.toLp 2 fun i =>
      ⟪liftedSpinor c y, covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) y i⟫ := by
    funext y; ext i; simp [liftedSpinorCurrent]
  rw [hJ, divergence_sub (da hf1) (da hf2)]
  have hg := (Fact.out : FirstOrderOperatorIdentities).divergence_inner_eq hP hM hDT x hx (da hΦ) (da hD)
  have hi := (Fact.out : ScalarIdentities).divergence_inner (e := m.orthonormalFrame) hP x hx (da hΦ) (da hcov)
  have hw := (Fact.out : SpinorSecondOrderCurvatureIdentities).chiralOperatorAdjoint_comp_eq hV hwf hA hΦ x hx
  rw [hg, hi]
  have e0 : covariantFirstOrderOperator m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) bifundamentalDoubletFirstRep.symbol (liftedSpinor c) x = bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c) x := rfl
  have e1 : covariantFirstOrderOperator m.orthonormalFrame (bifundamentalDoubletFirstRep.negativeSpinorConnection m.orthonormalFrame (liftedPotential c)) bifundamentalDoubletFirstRep.adjointSymbol (bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c)) x =
      -bifundamentalDoubletFirstRep.chiralOperatorAdjoint m.orthonormalFrame (liftedPotential c) (bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c)) x := by simp [QuaternionicRepresentation.chiralOperatorAdjoint]
  have e2 : divergence m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c)) x =
      divCovariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) x := rfl
  rw [e0, e1, e2, hw, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [inner_neg_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm ((bifundamentalDoubletFirstRep.imQuaternionTensorAction fun a => (selfDualFieldStrength m.orthonormalFrame (liftedPotential c) x) a) (liftedSpinor c x)) (liftedSpinor c x), QuaternionicRepresentation.inner_imQuaternionTensorAction]
  ring
end

theorem liftedSpinorCurrent_eq_comp_complexCoord [Fact InvariantUnderFiberTranslations] (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) :
    liftedSpinorCurrent m c = fun y => baseSpinorCurrent t m c (planeComplexCoord y) := by
  funext y
  obtain ⟨-, hD, -, hcov, -⟩ := (Fact.out : InvariantUnderFiberTranslations) m t c c (spinorField c) y
  have hcov' : covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) y = spinorCovariantDeriv m c (spinorField c) (planeComplexCoord y) := hcov
  ext i
  simp only [liftedSpinorCurrent, baseSpinorCurrent, spinorCurrent, PiLp.toLp_apply]
  rw [hD, hcov']; rfl

section
variable [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] {m : WarpedMetric} {U : Set ℂ} {c : ℂ → FieldSpace} (hm : m.IsSmoothPositiveOn U)
  (hc : ContDiffOn ℝ ∞ c U)
include hm hc

theorem baseSpinorCurrent_eq_comp_complexEmbedding (t : GaugeFactor 2 2 → ℝ) : baseSpinorCurrent t m c = fun z => liftedSpinorCurrent m c (complexEmbedding z) := by
  funext z; rw [liftedSpinorCurrent_eq_comp_complexCoord t]; simp only [complexCoord_complexEmbedding]

theorem contDiffOn_baseSpinorCurrent (t : GaugeFactor 2 2 → ℝ) : ContDiffOn ℝ ∞ (baseSpinorCurrent t m c) U := by
  rw [baseSpinorCurrent_eq_comp_complexEmbedding hm hc t]
  exact (contDiffOn_liftedSpinorCurrent hm hc).comp contDiff_complexEmbedding.contDiffOn fun z hz => by
    show planeComplexCoord (complexEmbedding z) ∈ U; rw [complexCoord_complexEmbedding]; exact hz

theorem contDiffOn_spinorCurrent (t : GaugeFactor 2 2 → ℝ) (j : Fin 4) : ContDiffOn ℝ ∞ (spinorCurrent t m c j) U :=
  contDiffOn_piLp_iff.1 (contDiffOn_baseSpinorCurrent hm hc t) j

theorem volumeDensity_mul_divergence_liftedSpinorCurrent [Fact WarpedCurvatureDivergenceFormulas] (t : GaugeFactor 2 2 → ℝ) {z : ℂ} (hz : z ∈ U) :
    m.volumeDensity z * divergence m.orthonormalFrame (0 : Connection ℝ) (liftedSpinorCurrent m c) (complexEmbedding z) =
      derivAlongReal (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * spinorCurrent t m c 0 y) z +
      derivAlongImag (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * spinorCurrent t m c 2 y) z := by
  have h := ((Fact.out : WarpedCurvatureDivergenceFormulas) m U hm z hz).2 (baseSpinorCurrent t m c) (differentiableAt_of_contDiffOn_of_isOpen (contDiffOn_baseSpinorCurrent hm hc t) hm.isOpen hz)
  rw [liftedSpinorCurrent_eq_comp_complexCoord t]; exact h
end
end SpinorCurrentSumOfSquares
end MonopoleEquations
