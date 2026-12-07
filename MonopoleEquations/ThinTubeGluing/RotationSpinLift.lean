import MonopoleEquations.ThinTubeGluing.PulledChartSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric Complex
open scoped Real
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

def rotationSpinLift (α : ℝ) : SpinGaugeMonoid 2 2 := rotationLift α 1

lemma rotationSpinLift_zero : rotationSpinLift 0 = 1 := by
  simp only [rotationSpinLift, rotationLift, neg_zero, zero_div, quaternionExpJ_zero]; rfl

lemma rotationSpinLift_add (α β : ℝ) : rotationSpinLift (α + β) = rotationSpinLift α * rotationSpinLift β := by
  simp only [rotationSpinLift, rotationLift, Prod.mk_mul_mk, quaternionExpJ_mul, mul_one]; congr 2 <;> ring_nf

lemma star_rotationSpinLift (α : ℝ) : star (rotationSpinLift α) = rotationSpinLift (-α) := by
  simp only [rotationSpinLift, rotationLift, Prod.star_def, star_quaternionExpJ, star_one]; congr 2 <;> ring_nf

lemma rotationSpinLift_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) : rotationSpinLift α ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrotU, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hrotU _ 1 (one_mem _)

lemma spinFrameChange_eq_rotationSpinLift (x₀ y : RealFourSpace) : spinFrameChange x₀ y = rotationSpinLift (-(chartBranchArg x₀ y / 2)) := by rw [spinFrameChange, ← rotationSpinLift, star_rotationSpinLift]

lemma bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

lemma positiveAction_mul (k k' : SpinGaugeMonoid 2 2) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.positiveAction (k * k') v = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.positiveAction k' v) := by
  rw [((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2 k k' |>.1]; rfl

lemma positiveAction_one (v : RepresentationSpace) : bifundamentalDoubletFirstRep.positiveAction 1 v = v := by
  rw [((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_isQuaternionicUnitary).1]; rfl

lemma equationSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (w : EquationSpace) : equationSymmetryAction (k * k') w = equationSymmetryAction k (equationSymmetryAction k' w) :=
  ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').2.1 w

lemma equationSymmetryAction_one [Fact FrameChangeActionProperties] (w : EquationSpace) : equationSymmetryAction 1 w = w := (Fact.out : FrameChangeActionProperties).2.2.1 w

lemma positiveAction_rotationSpinLift_comp (a b : ℝ) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.positiveAction (rotationSpinLift a) (bifundamentalDoubletFirstRep.positiveAction (rotationSpinLift b) v) = bifundamentalDoubletFirstRep.positiveAction (rotationSpinLift (a + b)) v := by
  rw [rotationSpinLift_add, positiveAction_mul]

lemma equationSymmetryAction_rotationSpinLift_comp [Fact FrameChangeActionProperties] (a b : ℝ) (w : EquationSpace) : equationSymmetryAction (rotationSpinLift a) (equationSymmetryAction (rotationSpinLift b) w) = equationSymmetryAction (rotationSpinLift (a + b)) w := by
  rw [rotationSpinLift_add, equationSymmetryAction_mul (rotationSpinLift_mem_unitary a) (rotationSpinLift_mem_unitary b)]

def negFirstFactor : GaugeAmbientAlgebra 2 2 := (![-1, 1], ![1, 1])

lemma star_negFirstFactor : star negFirstFactor = negFirstFactor := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [negFirstFactor]

lemma negFirstFactor_mul_comm (h : GaugeAmbientAlgebra 2 2) : negFirstFactor * h = h * negFirstFactor := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [negFirstFactor]

lemma negFirstFactor_mem_unitary : negFirstFactor ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff, star_negFirstFactor]
  constructor <;> refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [negFirstFactor]

lemma negFirstFactor_mul_mul_star (X : GaugeAmbientAlgebra 2 2) : negFirstFactor * X * star negFirstFactor = X := by
  rw [star_negFirstFactor]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp [negFirstFactor]

lemma adjointAction_negFirstFactor : InfinitesimalGaugeAlgebra.adjointAction negFirstFactor = 1 := by
  ext1 ξ
  simp only [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    negFirstFactor_mul_mul_star, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra, ContinuousLinearMap.one_apply]

lemma complexMulMatrix_one (a b : Fin 2) : complexMulMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]

lemma conjImMatrix_one (k l : Fin 3) : conjImMatrix 1 k l = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits]

lemma blockDiagonal_negFirstFactor (i j : BifundamentalIndex ⊕ Fin 2) :
    blockDiagonal (bifundamentalMatrix (negFirstFactor.1 0) (negFirstFactor.1 1) (negFirstFactor.2 0)) (doubletMatrix (negFirstFactor.1 0) (negFirstFactor.2 1)) i j = if i = j then -1 else 0 := by
  rcases i with ⟨a, k⟩ | b <;> rcases j with ⟨a', k'⟩ | b'
  · by_cases h1 : a = a' <;> by_cases h2 : k = k' <;> simp [blockDiagonal, bifundamentalMatrix, negFirstFactor, complexMulMatrix_one, conjImMatrix_one, h1, h2]
  · simp [blockDiagonal]
  · simp [blockDiagonal]
  · by_cases h1 : b = b' <;> simp [blockDiagonal, doubletMatrix, negFirstFactor, complexMulMatrix_one, h1]

lemma groupAction_negFirstFactor (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction negFirstFactor v = -v := by
  refine PiLp.ext fun i => ?_
  simp only [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, blockDiagonal_negFirstFactor]
  simp [mul_ite, Finset.sum_ite_eq]

lemma quaternionMul_neg_one (v : RepresentationSpace) : bifundamentalDoubletFirstRep.quaternionMul (-1) v = -v := by
  rw [map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl

lemma equationSymmetryAction_apply (k : SpinGaugeMonoid 2 2) (w : EquationSpace) :
    equationSymmetryAction k w = WithLp.toLp 2 (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) w.fst, bifundamentalDoubletFirstRep.negativeAction k w.snd) := rfl

lemma positiveAction_neg_spin_eq_negFirstFactor (v : RepresentationSpace) : bifundamentalDoubletFirstRep.positiveAction ((-1, -1, 1) : SpinGaugeMonoid 2 2) v = bifundamentalDoubletFirstRep.positiveAction ((1, 1, negFirstFactor) : SpinGaugeMonoid 2 2) v := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, groupAction_negFirstFactor]
  rw [quaternionMul_neg_one]; rfl

lemma equationSymmetryAction_neg_spin_eq_negFirstFactor (w : EquationSpace) : equationSymmetryAction ((-1, -1, 1) : SpinGaugeMonoid 2 2) w = equationSymmetryAction ((1, 1, negFirstFactor) : SpinGaugeMonoid 2 2) w := by
  rw [equationSymmetryAction_apply, equationSymmetryAction_apply]
  have hs := ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra 2 2) (W' := InfinitesimalGaugeAlgebra 2 2) (W'' := InfinitesimalGaugeAlgebra 2 2) 1 1
    (InfinitesimalGaugeAlgebra.adjointAction 1) (InfinitesimalGaugeAlgebra.adjointAction 1)).2.2.1
  simp only [QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, groupAction_negFirstFactor, adjointAction_negFirstFactor, InfinitesimalGaugeAlgebra.adjointAction_one]
  rw [show ((-1 : ℍ)) = -(1 : ℍ) from rfl] at *
  congr 2
  · have := ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra 2 2) (W' := InfinitesimalGaugeAlgebra 2 2) (W'' := InfinitesimalGaugeAlgebra 2 2) 1 1
      (1 : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2) (1 : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2)).2.2.1
    rw [this]
  · rw [quaternionMul_neg_one]; rfl

lemma mk_one_one_mem_unitary {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1, 1, h) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hh ⊢
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · show star (1 : ℍ) * 1 = 1; simp
  · show star (1 : ℍ) * 1 = 1; simp
  · exact hh.1
  · show (1 : ℍ) * star 1 = 1; simp
  · show (1 : ℍ) * star 1 = 1; simp
  · exact hh.2

lemma negationLift_mem_unitary [Fact FrameChangeActionProperties] : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, hrotU, -, hzK, -, hnG, -⟩ := (Fact.out : FrameChangeActionProperties)
  rw [hzK]; exact hrotU _ _ hnG

lemma imaginaryUnitGauge_mem_unitary [Fact FrameChangeActionProperties] : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact hnG

section
variable {R₁ R₂ : ℝ} {Nz : ℂ → MatterSpace → EquationSpace}

lemma admissiblePerturbation_apply_neg [Fact FrameChangeActionProperties] (hN : AnnularEquivariantPerturbation R₁ R₂ Nz) (z : ℂ) (w : MatterSpace) :
    Nz (-z) w = equationSymmetryAction (star negationLift) (Nz z (bifundamentalDoubletFirstRep.positiveAction negationLift w)) := by
  rw [hN.map_negationLift z w, ← equationSymmetryAction_mul (Unitary.star_mem negationLift_mem_unitary) negationLift_mem_unitary, Unitary.star_mul_self_of_mem negationLift_mem_unitary,
    equationSymmetryAction_one]

lemma equationSymmetryAction_star_apply_positiveAction [Fact FrameChangeActionProperties] (hN : AnnularEquivariantPerturbation R₁ R₂ Nz) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (z : ℂ)
    (v : MatterSpace) : equationSymmetryAction ((1, 1, star h) : SpinGaugeMonoid 2 2) (Nz z (bifundamentalDoubletFirstRep.positiveAction ((1, 1, h) : SpinGaugeMonoid 2 2) v)) = Nz z v := by
  have e1 : bifundamentalDoubletFirstRep.positiveAction ((1, 1, h) : SpinGaugeMonoid 2 2) v = bifundamentalDoubletFirstRep.groupAction h v := by
    simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl
  have e2 : ((1, 1, star h) : SpinGaugeMonoid 2 2) * (1, 1, h) = 1 := by
    simp only [Prod.mk_mul_mk, mul_one, Unitary.star_mul_self_of_mem hh]; rfl
  rw [e1, hN.map_groupAction z h hh v, ← equationSymmetryAction_mul (mk_one_one_mem_unitary (Unitary.star_mem hh)) (mk_one_one_mem_unitary hh), e2, equationSymmetryAction_one]

lemma imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = -1 := by ext <;> simp [imaginaryUnits]
lemma quaternionExpJ_pi_div_two : quaternionExpJ (π / 2) = imaginaryUnits 1 := by ext <;> simp [quaternionExpJ, imaginaryUnits]
lemma quaternionExpJ_neg_pi_div_two : quaternionExpJ (-π / 2) = -imaginaryUnits 1 := by ext <;> simp [quaternionExpJ, imaginaryUnits, neg_div]

lemma rotationSpinLift_pi : rotationSpinLift π = (-imaginaryUnits 1, imaginaryUnits 1, 1) := by simp [rotationSpinLift, rotationLift, quaternionExpJ_pi_div_two, quaternionExpJ_neg_pi_div_two]
lemma rotationSpinLift_neg_pi : rotationSpinLift (-π) = (imaginaryUnits 1, -imaginaryUnits 1, 1) := by
  simp only [rotationSpinLift, rotationLift, neg_neg, quaternionExpJ_pi_div_two, quaternionExpJ_neg_pi_div_two]

lemma star_imaginaryUnits_one : star (imaginaryUnits 1) = -imaginaryUnits 1 := by ext <;> simp [imaginaryUnits]

lemma star_negationLift : star negationLift = (-imaginaryUnits 1, imaginaryUnits 1, star imaginaryUnitGauge) := by
  show (star (imaginaryUnits 1), star (-imaginaryUnits 1), star imaginaryUnitGauge) = _
  rw [star_neg, star_imaginaryUnits_one, neg_neg]

lemma negationLift_mul_rotationSpinLift_pi : negationLift * rotationSpinLift π = ((1, 1, imaginaryUnitGauge) : SpinGaugeMonoid 2 2) := by
  rw [rotationSpinLift_pi]; simp only [negationLift, Prod.mk_mul_mk, mul_neg, neg_mul, imaginaryUnits_one_mul_self, neg_neg, mul_one]
lemma rotationSpinLift_neg_pi_mul_star_negationLift : rotationSpinLift (-π) * star negationLift = ((1, 1, star imaginaryUnitGauge) : SpinGaugeMonoid 2 2) := by
  rw [rotationSpinLift_neg_pi, star_negationLift]; simp only [Prod.mk_mul_mk, mul_neg, neg_mul, imaginaryUnits_one_mul_self, neg_neg, one_mul]
lemma negationLift_mul_rotationSpinLift_neg_pi : negationLift * rotationSpinLift (-π) = ((-1, -1, 1) : SpinGaugeMonoid 2 2) * (1, 1, imaginaryUnitGauge) := by
  rw [rotationSpinLift_neg_pi]; simp only [negationLift, Prod.mk_mul_mk, mul_neg, neg_mul, imaginaryUnits_one_mul_self, neg_neg, mul_one, one_mul]
lemma rotationSpinLift_pi_mul_star_negationLift : rotationSpinLift π * star negationLift = ((-1, -1, 1) : SpinGaugeMonoid 2 2) * (1, 1, star imaginaryUnitGauge) := by
  rw [rotationSpinLift_pi, star_negationLift]; simp only [Prod.mk_mul_mk, mul_neg, neg_mul, imaginaryUnits_one_mul_self, neg_neg, mul_one, one_mul]

lemma neg_one_neg_one_one_mem_unitary : ((-1, -1, 1) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff]; simp only [Prod.star_def, star_neg, star_one, Prod.mk_mul_mk, neg_mul_neg, mul_one]
  exact ⟨rfl, rfl⟩

theorem equationSymmetryAction_rhsFromZetaFrame_pulledChart [Fact FrameChangeActionProperties] (hN : AnnularEquivariantPerturbation R₁ R₂ Nz) {x₀ y : RealFourSpace} (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1)
    (v : MatterSpace) : equationSymmetryAction (spinFrameChange x₀ y) (rhsFromZetaFrame Nz (pulledChart x₀ y) (bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange x₀ y)) v)) = Nz (translatedCylinderPoint x₀ y) v := by
  have hu : planeComplexCoord (pulledChart x₀ y) = twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y) := by rw [pulledChart, complexCoord_ofCoords]
  simp only [DeckPeriodicTubeSolutions.rhsFromZetaFrame, DeckPeriodicTubeSolutions.toZetaFrame, DeckPeriodicTubeSolutions.spinFrameChange]
  rw [hu, spinFrameChange_eq_rotationSpinLift, star_rotationSpinLift, neg_neg]
  change equationSymmetryAction (rotationSpinLift _) (equationSymmetryAction (rotationSpinLift _) (Nz _ (bifundamentalDoubletFirstRep.positiveAction (star (rotationSpinLift _)) _))) = _
  rw [star_rotationSpinLift, positiveAction_rotationSpinLift_comp, equationSymmetryAction_rotationSpinLift_comp]
  simp only [chartBranchArg]
  rcases arg_twoThirdsPowBranch_cases (baseArg_mem_Ioc x₀) (translatedCylinderPoint_mem_branchHalfPlane hx hy) with ⟨ha, hz⟩ | ⟨ha, hz⟩ | ⟨ha, hz⟩ <;> rw [ha, hz]
  · rw [show -(branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) / 2) + branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) / 2 = 0 by ring, rotationSpinLift_zero, equationSymmetryAction_one,
      positiveAction_one]
  · rw [show -(branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) / 2) + (branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) + 2 * π) / 2 = π by ring,
      show -((branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) + 2 * π) / 2) + branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) / 2 = -π by ring,
      admissiblePerturbation_apply_neg hN, ← equationSymmetryAction_mul (rotationSpinLift_mem_unitary π) (Unitary.star_mem negationLift_mem_unitary), ← positiveAction_mul, negationLift_mul_rotationSpinLift_neg_pi, rotationSpinLift_pi_mul_star_negationLift,
      equationSymmetryAction_mul neg_one_neg_one_one_mem_unitary (mk_one_one_mem_unitary (Unitary.star_mem imaginaryUnitGauge_mem_unitary)), positiveAction_mul, equationSymmetryAction_neg_spin_eq_negFirstFactor, positiveAction_neg_spin_eq_negFirstFactor,
      ← equationSymmetryAction_mul (mk_one_one_mem_unitary negFirstFactor_mem_unitary) (mk_one_one_mem_unitary (Unitary.star_mem imaginaryUnitGauge_mem_unitary)), ← positiveAction_mul]
    have e1 : ((1, 1, negFirstFactor) : SpinGaugeMonoid 2 2) * (1, 1, star imaginaryUnitGauge) = (1, 1, star (negFirstFactor * imaginaryUnitGauge)) := by
      rw [star_mul, star_negFirstFactor, ← negFirstFactor_mul_comm]; simp only [Prod.mk_mul_mk, mul_one]
    have e2 : ((1, 1, negFirstFactor) : SpinGaugeMonoid 2 2) * (1, 1, imaginaryUnitGauge) = (1, 1, negFirstFactor * imaginaryUnitGauge) := by simp only [Prod.mk_mul_mk, mul_one]
    rw [e1, e2, equationSymmetryAction_star_apply_positiveAction hN (mul_mem negFirstFactor_mem_unitary imaginaryUnitGauge_mem_unitary)]
  · rw [show -(branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) / 2) + (branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) - 2 * π) / 2 = -π by ring,
      show -((branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) - 2 * π) / 2) + branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) / 2 = π by ring,
      admissiblePerturbation_apply_neg hN, ← equationSymmetryAction_mul (rotationSpinLift_mem_unitary (-π)) (Unitary.star_mem negationLift_mem_unitary), ← positiveAction_mul, negationLift_mul_rotationSpinLift_pi, rotationSpinLift_neg_pi_mul_star_negationLift,
      equationSymmetryAction_star_apply_positiveAction hN imaginaryUnitGauge_mem_unitary]
end

lemma arg_cubeRootOfUnity : arg cubeRootOfUnity = 2 * π / 3 := by
  have hp := Real.pi_pos
  rw [cubeRootOfUnity, ← Complex.log_im, Complex.log_exp (by simp; linarith) (by simp; linarith)]; simp

lemma complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

lemma distSeedOrbit_positiveAction_rotationSpinLift_pi [Fact RightHandSideProperties] (w : RepresentationSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (rotationSpinLift π) w) = distSeedOrbit w := by
  obtain ⟨-, -, -, -, -, -, -, hdz, -⟩ := (Fact.out : RightHandSideProperties)
  let L : DeckLattice := ⟨1, 1, one_ne_zero, one_pos⟩
  have h := (hdz L (complexEmbedding 1) (bifundamentalDoubletFirstRep.positiveAction (rotationSpinLift (π / 3)) w) 1 (one_mem _)).1
    (by rw [complexCoord_complexEmbedding]; exact one_ne_zero)
  have hdzx : planeComplexCoord (L.screwMotion (complexEmbedding 1)) = cubeRootOfUnity := by
    simp only [DeckLattice.screwMotion, DeckLattice.deckTransform, complexCoord_ofCoords, complexCoord_complexEmbedding, zpow_one, mul_one]
  simp only [DeckPeriodicTubeSolutions.framedDistSeedOrbit, DeckPeriodicTubeSolutions.toZetaFrame, DeckPeriodicTubeSolutions.spinFrameChange] at h
  rw [hdzx, complexCoord_complexEmbedding, arg_cubeRootOfUnity, Complex.arg_one] at h
  change distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (star (rotationSpinLift _)) (bifundamentalDoubletFirstRep.positiveAction (rotationSpinLift thirdTurnAngle) _)) = distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (star (rotationSpinLift _)) _) at h
  rw [star_rotationSpinLift, star_rotationSpinLift, positiveAction_rotationSpinLift_comp, positiveAction_rotationSpinLift_comp, positiveAction_rotationSpinLift_comp, thirdTurnAngle] at h
  rw [show -(0 / 2 : ℝ) + 2 * π / 3 + π / 3 = π by ring,
    show -(2 * π / 3 / 2) + π / 3 = 0 by ring, rotationSpinLift_zero, positiveAction_one] at h
  exact h

lemma distSeedOrbit_positiveAction_rotationSpinLift_neg_pi [Fact RightHandSideProperties] (w : RepresentationSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (rotationSpinLift (-π)) w) = distSeedOrbit w := by
  rw [← distSeedOrbit_positiveAction_rotationSpinLift_pi, positiveAction_rotationSpinLift_comp, show π + -π = 0 by ring, rotationSpinLift_zero, positiveAction_one]

lemma distSeedOrbit_positiveAction_spinFrameChange [Fact RightHandSideProperties] {x₀ y : RealFourSpace} (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) (w : RepresentationSpace) :
    distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (spinFrameChange x₀ y) w) = framedDistSeedOrbit (pulledChart x₀ y) w := by
  have hu : planeComplexCoord (pulledChart x₀ y) = twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y) := by rw [pulledChart, complexCoord_ofCoords]
  simp only [DeckPeriodicTubeSolutions.framedDistSeedOrbit, DeckPeriodicTubeSolutions.toZetaFrame, DeckPeriodicTubeSolutions.spinFrameChange]
  rw [hu, spinFrameChange_eq_rotationSpinLift]
  change distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (rotationSpinLift _) w) = distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction (star (rotationSpinLift _)) w)
  rw [star_rotationSpinLift]
  simp only [chartBranchArg]
  rcases arg_twoThirdsPowBranch_cases (baseArg_mem_Ioc x₀) (translatedCylinderPoint_mem_branchHalfPlane hx hy) with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha]
  · rw [show -((branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) + 2 * π) / 2) = -π + -(branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) / 2) by ring,
      ← positiveAction_rotationSpinLift_comp, distSeedOrbit_positiveAction_rotationSpinLift_neg_pi]
  · rw [show -((branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) - 2 * π) / 2) = π + -(branchArg (baseArg x₀) (translatedCylinderPoint x₀ y) / 2) by ring,
      ← positiveAction_rotationSpinLift_comp, distSeedOrbit_positiveAction_rotationSpinLift_pi]
end BranchedChartPullback
end MonopoleEquations
