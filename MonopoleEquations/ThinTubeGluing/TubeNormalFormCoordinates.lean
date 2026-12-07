import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.ConnectionsAndCurvature.FrameDirectionalDerivative
import MonopoleEquations.BubblingCompactness.ConvergenceHypothesesLocalAnalysis
import MonopoleEquations.BubblingCompactness.ConvergenceHypothesesGlobalLimit
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeNormalForm

theorem ofCoords_apply_zero (u : ℂ) (δ μ : ℝ) : ofCoords u δ μ 0 = u.re := rfl
theorem ofCoords_apply_one (u : ℂ) (δ μ : ℝ) : ofCoords u δ μ 1 = δ := rfl
theorem ofCoords_apply_two (u : ℂ) (δ μ : ℝ) : ofCoords u δ μ 2 = u.im := rfl
theorem ofCoords_apply_three (u : ℂ) (δ μ : ℝ) : ofCoords u δ μ 3 = μ := rfl
theorem complexCoord_ofCoords (u : ℂ) (δ μ : ℝ) : planeComplexCoord (ofCoords u δ μ) = u := Complex.ext rfl rfl
theorem ofCoords_complexCoord (x : RealFourSpace) : ofCoords (planeComplexCoord x) (x 1) (x 3) = x := by
  ext i; fin_cases i <;> rfl
theorem ofCoords_ofReal_mul (t : ℝ) (u : ℂ) (δ μ : ℝ) : ofCoords ((t : ℂ) * u) δ μ = ofCoords 0 δ μ + t • complexEmbedding u := by
  ext i; fin_cases i <;> simp [ofCoords, complexEmbedding]
theorem complexEmbedding_eq (u : ℂ) : complexEmbedding u = u.re • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
    u.im • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [complexEmbedding]

theorem orthonormalFrame_apply (x v : RealFourSpace) (j : Fin 4) : branchedCoverMetric.orthonormalFrame x v j = branchedCoverMetric.frameScales (planeComplexCoord x) j * v j := by
  simp [WarpedMetric.orthonormalFrame]
theorem orthonormalFrame_basisVector (x : RealFourSpace) (i : Fin 4) :
    branchedCoverMetric.orthonormalFrame.basisVector i x = branchedCoverMetric.frameScales (planeComplexCoord x) i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; rw [Frame.basisVector, orthonormalFrame_apply]; by_cases h : j = i <;> simp [h]
theorem flat_basisVector (x : RealFourSpace) (i : Fin 4) : Frame.flat.basisVector i x = EuclideanSpace.single i (1 : ℝ) := rfl
theorem frameScales_two (u : ℂ) : branchedCoverMetric.frameScales u 2 = branchedCoverMetric.frameScales u 0 := rfl
theorem frameScales_zero (u : ℂ) : branchedCoverMetric.frameScales u 0 = Real.exp (-branchedCoverMetric.logConformalFactor u) := rfl
theorem frameScales_pos (u : ℂ) (i : Fin 4) : 0 < branchedCoverMetric.frameScales u i := by
  have chi_le : ∀ z, radialCutoff z ≤ 1 := fun z => Real.smoothTransition.le_one _
  have hP : ∀ z : ℂ, 0 < 1 + (1 - (1 - 0) * radialCutoff z) * (Real.cosh z.re - 1) := fun z => by
    have := chi_le z; have := Real.one_le_cosh z.re; nlinarith
  have hQ : ∀ z : ℂ, 0 < 1 + (1 - (1 - 0) * radialCutoff z) * (Real.cosh z.im - 1) := fun z => by
    have := chi_le z; have := Real.one_le_cosh z.im; nlinarith
  fin_cases i
  · exact Real.exp_pos _
  · exact inv_pos.2 (hP _)
  · exact Real.exp_pos _
  · exact inv_pos.2 (hQ _)

theorem contDiff_frameScales_complexCoord [Fact CoverCoordinateDeckProperties] (i : Fin 4) : ContDiff ℝ ∞ fun x : RealFourSpace => branchedCoverMetric.frameScales (planeComplexCoord x) i := by
  obtain ⟨c1, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have h1 : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.1 c1.contDiffOn
  have h2 := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).contDiff.comp
    (h1.clm_apply (contDiff_const (c := EuclideanSpace.single i (1 : ℝ))))
  convert h2 using 1
  ext x; simp [orthonormalFrame_apply]

def coordinatePotential (A : GaugePotential 2 2) : GaugePotential 2 2 := fun y => WithLp.toLp 2 fun j => (branchedCoverMetric.frameScales (planeComplexCoord y) j)⁻¹ • A y j

theorem contDiffOn_coordinatePotential [Fact CoverCoordinateDeckProperties] {A : GaugePotential 2 2} {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (coordinatePotential A) U := by
  apply MonopoleEquations.contDiffOn_toLp
  intro j
  have hd : ContDiff ℝ ∞ fun x : RealFourSpace => (branchedCoverMetric.frameScales (planeComplexCoord x) j)⁻¹ :=
    (contDiff_frameScales_complexCoord j).inv fun x => (frameScales_pos _ j).ne'
  have hc : ContDiffOn ℝ ∞ (fun y => A y j) U :=
    ((PiLp.proj 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra 2 2) j).contDiff.comp_contDiffOn hA :)
  exact hd.contDiffOn.smul hc

theorem orthonormalFrame_directionalDeriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (x : RealFourSpace) (i : Fin 4) :
    branchedCoverMetric.orthonormalFrame.directionalDeriv i f x = branchedCoverMetric.frameScales (planeComplexCoord x) i • Frame.flat.directionalDeriv i f x := by
  simp [Frame.directionalDeriv, orthonormalFrame_basisVector, flat_basisVector]

theorem gaugeTransform_orthonormalFrame (G : RealFourSpace → GaugeAmbientAlgebra 2 2) (A : GaugePotential 2 2) (x : RealFourSpace) (i : Fin 4) :
    gaugeTransform branchedCoverMetric.orthonormalFrame G A x i = branchedCoverMetric.frameScales (planeComplexCoord x) i • gaugeTransform Frame.flat G (coordinatePotential A) x i := by
  have hne := (frameScales_pos (planeComplexCoord x) i).ne'
  simp only [gaugeTransform, orthonormalFrame_directionalDeriv, coordinatePotential, PiLp.toLp_apply, map_smul, smul_sub, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ hne, one_smul]

theorem ineffectiveKernel_properties [Fact CoverCoordinateDeckProperties] : ineffectiveKernel.Finite ∧ 1 ∈ ineffectiveKernel ∧ ∀ γ ∈ ineffectiveKernel, star γ ∈ ineffectiveKernel ∧ (∀ g, γ * g = g * γ) ∧
    InfinitesimalGaugeAlgebra.adjointAction γ = 1 ∧ γ * γ = 1 ∧ (∀ γ' ∈ ineffectiveKernel, γ * γ' ∈ ineffectiveKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧
    bifundamentalDoubletFirstRep.IsIneffectiveCentral (1, 1, γ) ∧ (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ ∀ y, equationSymmetryAction (1, 1, γ) y = y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact h

theorem eq_of_continuous_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → GaugeAmbientAlgebra 2 2}
    (hf : Continuous f) (hG : ∀ p, f p ∈ ineffectiveKernel) (p q : X) : f p = f q := by
  have hl : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have : ∀ᶠ y in 𝓝 x, f y ∈ ball (f x) 2 := hf.continuousAt (ball_mem_nhds _ (by norm_num))
    filter_upwards [this] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    exact (((ineffectiveKernel_properties.2.2 (f y) (hG y)).2.2.2.2.1 (f x) (hG x)).2 hy)
  exact hl.apply_eq_of_preconnectedSpace p q

theorem mem_unitary_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : γ ∈ unitary (GaugeAmbientAlgebra 2 2) := h.1
theorem groupAction_eq_one_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : bifundamentalDoubletFirstRep.groupAction γ = 1 := h.2

def gammaSubgroup [Fact CoverCoordinateDeckProperties] : Subgroup (unitary (GaugeAmbientAlgebra 2 2)) where
  carrier := {g | (g : GaugeAmbientAlgebra 2 2) ∈ ineffectiveKernel}
  mul_mem' := fun {a b} ha hb => by
    simpa using ((ineffectiveKernel_properties.2.2 _ ha).2.2.2.2.1 _ hb).1
  one_mem' := by simpa using ineffectiveKernel_properties.2.1
  inv_mem' := fun {a} ha => by
    show ((a⁻¹ : unitary (GaugeAmbientAlgebra 2 2)) : GaugeAmbientAlgebra 2 2) ∈ ineffectiveKernel
    rw [← Unitary.star_eq_inv, Unitary.coe_star]; exact (ineffectiveKernel_properties.2.2 _ ha).1

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

theorem bifundamentalDoubletFirstRep_groupAction_mul (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]; rfl
theorem groupAction_one_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl
theorem groupAction_star_groupAction_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := by
  rw [← bifundamentalDoubletFirstRep_groupAction_mul, (Unitary.mem_iff.1 hg).1, groupAction_one_apply]
theorem quaternionMul_groupAction (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) := by
  have := congrArg (fun T : MatterSpace →L[ℝ] MatterSpace => T v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a)
  exact this.symm
theorem quaternionMul_neg_one (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (-1) v = -v := by
  rw [map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl

theorem toZetaFrame_eq_quaternionMul (x : RealFourSpace) (v : MatterSpace) : toZetaFrame x v = bifundamentalDoubletFirstRep.quaternionMul (star (spinFrameChange (planeComplexCoord x))).1 v := by
  show bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (planeComplexCoord x))) v = _
  rw [QuaternionicRepresentation.positiveAction]
  have : (star (spinFrameChange (planeComplexCoord x))).2.2 = 1 := by simp [spinFrameChange, rotationLift]
  rw [this, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, mul_one]
theorem toZetaFrame_groupAction (x : RealFourSpace) (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : toZetaFrame x (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g (toZetaFrame x v) := by
  rw [toZetaFrame_eq_quaternionMul, toZetaFrame_eq_quaternionMul, quaternionMul_groupAction]

def centralSignFlip : GaugeAmbientAlgebra 2 2 := centralElement ![-1, 1] ![1, 1]
theorem centralSignFlip_mem_unitary : centralSignFlip ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]; constructor <;> intro a <;> fin_cases a <;> simp [centralSignFlip, centralElement]
theorem centralSignFlip_mul_comm (g : GaugeAmbientAlgebra 2 2) : centralSignFlip * g = g * centralSignFlip :=
  Prod.ext (funext fun a => by fin_cases a <;> simp [centralSignFlip, centralElement]) (funext fun b => by fin_cases b <;> simp [centralSignFlip, centralElement, mul_comm])
theorem groupAction_centralSignFlip (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction centralSignFlip v = -v := by
  ext1 i
  rcases i with ⟨a, k⟩ | b
  · simp only [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, centralSignFlip, centralElement]
    simp [Fintype.sum_sum_type, blockDiagonal, bifundamentalMatrix, complexMulMatrix_one, conjImMatrix_one]
    rw [Finset.sum_eq_single (a, k)]
    · simp
    · rintro ⟨a', k'⟩ - h; simp only at h ⊢; split_ifs with h1 h2 <;> simp_all
    · simp
  · simp only [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, centralSignFlip, centralElement]
    simp [Fintype.sum_sum_type, blockDiagonal, doubletMatrix, complexMulMatrix_one]
    fin_cases b <;> simp
theorem quaternionExpJ_neg_pi : quaternionExpJ (-Real.pi) = -1 := by ext <;> simp [quaternionExpJ]

end TubeNormalForm
end MonopoleEquations
