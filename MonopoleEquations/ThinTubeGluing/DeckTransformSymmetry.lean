import MonopoleEquations.ThinTubeGluing.TubeMulTranslation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeApply
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeNormalForm

theorem potentialPart_contDiffOn {ρ : ℝ} {c : RealFourSpace → FieldSpace} (hc : ContDiffOn ℝ ∞ c (tube ρ)) : ContDiffOn ℝ ∞ (potentialPart c) (tube ρ) :=
  ((orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn hc :)
theorem spinorPart_contDiffOn {ρ : ℝ} {c : RealFourSpace → FieldSpace} (hc : ContDiffOn ℝ ∞ c (tube ρ)) : ContDiffOn ℝ ∞ (spinorPart c) (tube ρ) :=
  ((orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn hc :)

theorem norm_cubeRootOfUnity [Fact CoverCoordinateDeckProperties] : ‖cubeRootOfUnity‖ = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact h
theorem cubeRootOfUnity_pow_three [Fact CoverCoordinateDeckProperties] : cubeRootOfUnity ^ 3 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact h
theorem deckTransform_deckTransform [Fact CoverCoordinateDeckProperties] (L : DeckLattice) (a b a' b' : ℤ) (x : RealFourSpace) :
    L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h L).2.2.2.1 a b a' b' x
theorem screwMotion_eq_mulTranslateMap (L : DeckLattice) : L.screwMotion = mulTranslateMap cubeRootOfUnity L.screwShift 0 := by
  funext x; simp [DeckLattice.screwMotion, DeckLattice.deckTransform, mulTranslateMap]
theorem translation_eq_mulTranslateMap (L : DeckLattice) : L.translation = mulTranslateMap 1 0 L.translationPeriod := by
  funext x; simp [DeckLattice.translation, DeckLattice.deckTransform, mulTranslateMap]
theorem deckTransform_three_zero_eq_mulTranslateMap [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : L.deckTransform 3 0 = mulTranslateMap 1 (3 * L.screwShift) 0 := by
  funext x
  have : cubeRootOfUnity ^ (3 : ℤ) = 1 := by rw [zpow_ofNat, cubeRootOfUnity_pow_three]
  simp [DeckLattice.deckTransform, mulTranslateMap, this]
theorem cubeRootOfUnity_eq_exp : cubeRootOfUnity = Complex.exp (↑thirdTurnAngle * Complex.I) := rfl
theorem one_eq_exp_zero_mul_I : (1 : ℂ) = Complex.exp (↑(0 : ℝ) * Complex.I) := by simp
theorem mulTranslateMap_apply_one (w : ℂ) (a b : ℝ) (y : RealFourSpace) : mulTranslateMap w a b y 1 = y 1 + a := rfl
theorem mulTranslateMap_apply_three (w : ℂ) (a b : ℝ) (y : RealFourSpace) : mulTranslateMap w a b y 3 = y 3 + b := rfl
theorem complexCoord_mulTranslateMap (w : ℂ) (a b : ℝ) (y : RealFourSpace) : planeComplexCoord (mulTranslateMap w a b y) = w * planeComplexCoord y := complexCoord_ofCoords _ _ _
theorem mulTranslateMap_one_eq_add (a b : ℝ) (y : RealFourSpace) : mulTranslateMap 1 a b y = y + ofCoords 0 a b := by
  ext i; fin_cases i <;> simp [mulTranslateMap, ofCoords, planeComplexCoord]

theorem fieldSymmetryAction_mul [Fact FrameChangeActionProperties] {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2))
    (v : FieldSpace) : fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 v
theorem rotationLift_mem_unitary [Fact FrameChangeActionProperties] (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.1 α h hh
theorem rotationLift_add_mul [Fact FrameChangeActionProperties] (α β : ℝ) (h h' : GaugeAmbientAlgebra 2 2) : rotationLift (α + β) (h * h') = rotationLift α h * rotationLift β h' :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.1 α β h h'
theorem fieldSymmetryAction_rotationLift_fst [Fact FrameChangeActionProperties] (α : ℝ) (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) :
    (fieldSymmetryAction (rotationLift α h) v).fst 0 = InfinitesimalGaugeAlgebra.adjointAction h (Real.cos α • v.fst 0 + Real.sin α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 2 = InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin α • v.fst 0 + Real.cos α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 1) ∧ (fieldSymmetryAction (rotationLift α h) v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h24, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact h24 α h v
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := by
  simp [fieldSymmetryAction]

theorem eq_fieldSymmetryAction_deckTransform_three [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hE : IsDeckEquivariantField L ρ h c) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    c x = fieldSymmetryAction (rotationLift (2 * Real.pi) (h * h * h)) (c (L.deckTransform 3 0 x)) := by
  have hz1 : L.screwMotion x ∈ tube ρ := by rw [screwMotion_eq_mulTranslateMap]; exact mulTranslateMap_mem_tube norm_cubeRootOfUnity _ _ hx
  have hz2 : L.screwMotion (L.screwMotion x) ∈ tube ρ := by rw [screwMotion_eq_mulTranslateMap]; exact mulTranslateMap_mem_tube norm_cubeRootOfUnity _ _ (by rw [← screwMotion_eq_mulTranslateMap]; exact hz1)
  have hk := rotationLift_mem_unitary thirdTurnAngle hh
  have h3 : L.screwMotion (L.screwMotion (L.screwMotion x)) = L.deckTransform 3 0 x := by
    simp only [DeckLattice.screwMotion, deckTransform_deckTransform]; norm_num
  rw [(hE x hx).1, (hE _ hz1).1, (hE _ hz2).1, h3, ← fieldSymmetryAction_mul hk hk, ← fieldSymmetryAction_mul (mul_mem hk hk) hk,
    ← rotationLift_add_mul, ← rotationLift_add_mul, show thirdTurnAngle + thirdTurnAngle + thirdTurnAngle = 2 * Real.pi by unfold thirdTurnAngle; ring]

theorem potentialPart_eq_adjointAction_deckTransform_three [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hE : IsDeckEquivariantField L ρ h c) {x : RealFourSpace} (hx : x ∈ tube ρ) (i : Fin 4) :
    potentialPart c x i = InfinitesimalGaugeAlgebra.adjointAction (h * h * h) (potentialPart c (L.deckTransform 3 0 x) i) := by
  have := eq_fieldSymmetryAction_deckTransform_three hh hE hx
  obtain ⟨r0, r2, r1, r3⟩ := fieldSymmetryAction_rotationLift_fst (2 * Real.pi) (h * h * h) (c (L.deckTransform 3 0 x))
  simp only [Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul, add_zero, zero_add, neg_zero] at r0 r2
  simp only [potentialPart]
  rw [this]
  fin_cases i
  · exact r0
  · exact r1
  · exact r2
  · exact r3

theorem spinorPart_eq_neg_groupAction_deckTransform_three [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hE : IsDeckEquivariantField L ρ h c) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    spinorPart c x = -bifundamentalDoubletFirstRep.groupAction (h * h * h) (spinorPart c (L.deckTransform 3 0 x)) := by
  simp only [spinorPart]
  rw [eq_fieldSymmetryAction_deckTransform_three hh hE hx, fieldSymmetryAction_snd, QuaternionicRepresentation.positiveAction]
  have : (rotationLift (2 * Real.pi) (h * h * h)).1 = -1 := by
    show quaternionExpJ (-(2 * Real.pi) / 2) = -1
    rw [show -(2 * Real.pi) / 2 = -Real.pi by ring]; exact quaternionExpJ_neg_pi
  rw [this]
  show bifundamentalDoubletFirstRep.quaternionMul (-1) (bifundamentalDoubletFirstRep.groupAction (h * h * h) _) = _
  rw [quaternionMul_neg_one]

theorem adjointAction_mul (g g' : GaugeAmbientAlgebra 2 2) (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction (g * g') ξ = InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction g' ξ) := by
  rw [InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl
theorem adjointAction_of_central {κ : GaugeAmbientAlgebra 2 2} (hκ : κ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hc : ∀ g, κ * g = g * κ) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    InfinitesimalGaugeAlgebra.adjointAction κ ξ = ξ := by
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, hc, mul_assoc, (Unitary.mem_iff.1 hκ).2, mul_one, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]
theorem central_mul_mul_star_eq {κ m X Y : GaugeAmbientAlgebra 2 2} (hκ : κ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hκc : ∀ g, κ * g = g * κ)
    (hm : m ∈ unitary (GaugeAmbientAlgebra 2 2)) : κ * X * m * star (κ * Y * m) = X * star Y := by
  rw [star_mul, star_mul]
  calc κ * X * m * (star m * (star Y * star κ)) = κ * (X * (m * star m) * star Y) * star κ := by
        simp only [mul_assoc]
    _ = κ * (X * star Y) * star κ := by rw [(Unitary.mem_iff.1 hm).2, mul_one]
    _ = X * star Y := by rw [hκc, mul_assoc, (Unitary.mem_iff.1 hκ).2, mul_one]
theorem adjointAction_central_mul_star {κ m Y : GaugeAmbientAlgebra 2 2} (hκ : κ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hκc : ∀ g, κ * g = g * κ)
    (hm : m ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction (κ * Y * m) (InfinitesimalGaugeAlgebra.adjointAction (star m) ξ) = InfinitesimalGaugeAlgebra.adjointAction Y ξ := by
  rw [← adjointAction_mul, mul_assoc (κ * Y), (Unitary.mem_iff.1 hm).2, mul_one, adjointAction_mul, adjointAction_of_central hκ hκc]

theorem gaugeTransform_mulTranslateMap_one_eq [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {A : GaugePotential 2 2} {G : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG : IsSmoothUnitaryOn G (tube ρ))
    {a b : ℝ} {κ m : GaugeAmbientAlgebra 2 2} (hκ : κ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hκc : ∀ g, κ * g = g * κ)
    (hm : m ∈ unitary (GaugeAmbientAlgebra 2 2)) (hGT : ∀ y ∈ tube ρ, G (mulTranslateMap 1 a b y) = κ * G y * m)
    (hAT : ∀ y ∈ tube ρ, ∀ i, A (mulTranslateMap 1 a b y) i = InfinitesimalGaugeAlgebra.adjointAction (star m) (A y i)) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    gaugeTransform branchedCoverMetric.orthonormalFrame G A (mulTranslateMap 1 a b x) = gaugeTransform branchedCoverMetric.orthonormalFrame G A x := by
  have hGd : DifferentiableAt ℝ G x :=
    (hG.contDiffOn.contDiffAt ((isOpen_tube ρ).mem_nhds hx)).differentiableAt (by simp)
  have hfd : ∀ w, fderiv ℝ G (mulTranslateMap 1 a b x) w = κ * fderiv ℝ G x w * m := by
    intro w
    have e1 : fderiv ℝ (fun y => G (y + ofCoords 0 a b)) x = fderiv ℝ G (x + ofCoords 0 a b) := fderiv_comp_add_right _
    have e2 : (fun y => G (y + ofCoords 0 a b)) =ᶠ[𝓝 x]
        fun y => ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra 2 2) κ m (G y) := by
      filter_upwards [(isOpen_tube ρ).mem_nhds hx] with y hy
      rw [← mulTranslateMap_one_eq_add, hGT y hy]; simp
    have e3 := (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra 2 2) κ m).hasFDerivAt.comp x hGd.hasFDerivAt
    have e3' : HasFDerivAt (fun y => ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra 2 2) κ m (G y))
      ((ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra 2 2) κ m).comp (fderiv ℝ G x)) x := e3
    rw [mulTranslateMap_one_eq_add, ← e1, e2.fderiv_eq, e3'.fderiv]
    simp
  ext1 i
  simp only [gaugeTransform, PiLp.toLp_apply, Frame.directionalDeriv, orthonormalFrame_basisVector, complexCoord_mulTranslateMap, one_mul]
  rw [hfd, hGT x hx, hAT x hx, adjointAction_central_mul_star hκ hκc hm, central_mul_mul_star_eq hκ hκc hm]

def projCoordsOneThree : RealFourSpace →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj (1 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4))
theorem projCoordsOneThree_apply (y : RealFourSpace) : projCoordsOneThree y = (y 1, y 3) := rfl

theorem fderiv_comp_coordsOneThree_eq_zero {G1 : ℝ × ℝ → GaugeAmbientAlgebra 2 2} (hG1 : Differentiable ℝ G1) (x : RealFourSpace) (i : Fin 4) (hi : i = 0 ∨ i = 2) :
    fderiv ℝ (fun y : RealFourSpace => G1 (y 1, y 3)) x (EuclideanSpace.single i 1) = 0 := by
  have h := (hG1 (projCoordsOneThree x)).hasFDerivAt.comp x projCoordsOneThree.hasFDerivAt
  have : (fun y : RealFourSpace => G1 (y 1, y 3)) = G1 ∘ projCoordsOneThree := rfl
  rw [this, h.fderiv]
  rcases hi with rfl | rfl <;> simp [projCoordsOneThree, Prod.mk_zero_zero]

theorem isRadialOnTube_mul_of_coordsOneThree [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {A : GaugePotential 2 2} {G0 : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG0 : IsSmoothUnitaryOn G0 (tube ρ))
    (hA : ContDiffOn ℝ ∞ A (tube ρ)) (hR : IsRadialOnTube ρ (gaugeTransform branchedCoverMetric.orthonormalFrame G0 A)) {G1 : ℝ × ℝ → GaugeAmbientAlgebra 2 2}
    (hG1 : ContDiff ℝ ∞ G1) (hG1u : ∀ p, G1 p ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    IsSmoothUnitaryOn (fun y => G1 (y 1, y 3) * G0 y) (tube ρ) ∧ IsRadialOnTube ρ (gaugeTransform branchedCoverMetric.orthonormalFrame (fun y => G1 (y 1, y 3) * G0 y) A) := by
  have hU1 : IsSmoothUnitaryOn (fun y : RealFourSpace => G1 (y 1, y 3)) (tube ρ) :=
    ⟨(hG1.comp projCoordsOneThree.contDiff).contDiffOn, fun y _ => hG1u _⟩
  have hgc := ((Fact.out : CurvatureGaugeCovariant) 2 2 branchedCoverMetric.orthonormalFrame (tube ρ) A G0 (orthonormalFrame_isSmoothOn (isOpen_tube ρ)) hA hG0).2.2.2.1 _ hU1
  refine ⟨⟨hU1.contDiffOn.mul hG0.contDiffOn, fun y hy => mul_mem (hG1u _) (hG0.mem_unitary y hy)⟩, fun x hx => ?_⟩
  rw [← hgc hx]
  have hdiff : Differentiable ℝ G1 := hG1.differentiable (by simp)
  have key : ∀ i : Fin 4, (i = 0 ∨ i = 2) → gaugeTransform branchedCoverMetric.orthonormalFrame (fun y => G1 (y 1, y 3)) (gaugeTransform branchedCoverMetric.orthonormalFrame G0 A) x i =
      InfinitesimalGaugeAlgebra.adjointAction (G1 (x 1, x 3)) (gaugeTransform branchedCoverMetric.orthonormalFrame G0 A x i) := by
    intro i hi
    have hz : branchedCoverMetric.orthonormalFrame.directionalDeriv i (fun y => G1 (y 1, y 3)) x = 0 := by
      rw [orthonormalFrame_directionalDeriv]; simp only [Frame.directionalDeriv, flat_basisVector]; rw [fderiv_comp_coordsOneThree_eq_zero hdiff x i hi, smul_zero]
    show InfinitesimalGaugeAlgebra.adjointAction (G1 (x 1, x 3)) (gaugeTransform branchedCoverMetric.orthonormalFrame G0 A x i) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (branchedCoverMetric.orthonormalFrame.directionalDeriv i (fun y => G1 (y 1, y 3)) x * star (G1 (x 1, x 3))) = _
    rw [hz, zero_mul, map_zero, sub_zero]
  rw [key 0 (Or.inl rfl), key 2 (Or.inr rfl), ← map_smul, ← map_smul, ← map_add, hR x hx, map_zero]

end TubeNormalForm
end MonopoleEquations
