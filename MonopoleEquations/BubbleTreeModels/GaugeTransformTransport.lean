import MonopoleEquations.BubbleTreeModels.GaugeSimilarOn
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSimilarityInvariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem segmentParallelTransport_congr {A A' : GaugePotential r s} {x y : RealFourSpace} (h : EqOn A A' (segment ℝ x y)) : segmentParallelTransport A x y = segmentParallelTransport A' x y := by
  have : IsSegmentParallelTransport A x y = IsSegmentParallelTransport A' x y := by
    funext T
    refine propext (and_congr_right fun _ => forall₂_congr fun σ hσ => ?_)
    have : x + σ • (y - x) ∈ segment ℝ x y := by
      rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩
    rw [h this]
  simp only [segmentParallelTransport, this]

theorem segmentParallelTransport_gaugeTransform [Fact SegmentTransportProperties] {U : Set RealFourSpace} (hU : IsOpen U) (hc : Convex ℝ U) {A A' : GaugePotential r s}
    {g : RealFourSpace → GaugeAmbientAlgebra r s} (hA' : ContDiffOn ℝ ∞ A' U) (hg : IsSmoothUnitaryOn g U)
    (h : EqOn A (gaugeTransform Frame.flat g A') U) {x y : RealFourSpace} (hx : x ∈ U) (hy : y ∈ U) :
    segmentParallelTransport A x y = g y * segmentParallelTransport A' x y * star (g x) := by
  have hs := hc.segment_subset hx hy
  have c := hA'.continuousOn.mono hs
  rw [segmentParallelTransport_congr (h.mono hs)]
  exact (((Fact.out : SegmentTransportProperties) r s U A' hU hc hA').2.2.2 A' x y c c).2 U g hU hs hg

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem segmentParallelTransport_coordinatePotential_gaugeTransform [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] {U : Set RealFourSpace} (hc : Convex ℝ U) {e : Frame}
    (he : e.IsSmoothOn U) {A A' : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hA' : ContDiffOn ℝ ∞ A' U) (hg : IsSmoothUnitaryOn g U)
    (h : EqOn A (gaugeTransform e g A') U) {x y : RealFourSpace} (hx : x ∈ U) (hy : y ∈ U) :
    segmentParallelTransport (coordinatePotential e A) x y = g y * segmentParallelTransport (coordinatePotential e A') x y * star (g x) := by
  have H := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A' (flat_isSmoothOn he.isOpen) he contDiffOn_id
    (mapsTo_id _) (fun x hx => by
      rw [fderiv_id]; exact ((he.isInvertible x hx).self_comp_inverse).symm) hA'
  refine segmentParallelTransport_gaugeTransform he.isOpen hc H.1 hg (fun z hz => ?_) hx hy
  refine Eq.trans ?_ (H.2.2.2 g hg.contDiffOn hz)
  simp only [coordinatePotential, pullbackPotential, id, h hz]

theorem fderiv_const_add_continuousLinearMap (b : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (x : RealFourSpace) : fderiv ℝ (fun y => b + L y) x = L :=
  (L.hasFDerivAt.const_add b).fderiv

theorem contDiffOn_and_fieldStrength_pullbackPotential_affine [Fact FieldStrengthPullbackNaturality] (b : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ (pullbackPotential A (fun y => b + L y) fun _ => L) univ ∧ ∀ x i j,
      fieldStrength Frame.flat (pullbackPotential A (fun y => b + L y) fun _ => L) x i j =
        ∑ m, ∑ n, (matrixEntry L m i * matrixEntry L n j) • fieldStrength Frame.flat A (b + L x) m n := by
  have H := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat univ univ (fun y => b + L y) (fun _ => L) A
    (flat_isSmoothOn isOpen_univ) (flat_isSmoothOn isOpen_univ) (contDiff_const.add L.contDiff).contDiffOn
    (mapsTo_univ _ _) (fun x _ => by rw [fderiv_const_add_continuousLinearMap]; rfl) hA.contDiffOn
  exact ⟨H.1, fun x => H.2.1 x trivial⟩

theorem segmentParallelTransport_similarityMap_gaugeTransform [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] {A A' : GaugePotential r s} {u : RealFourSpace → GaugeAmbientAlgebra r s}
    {w : RealFourSpace × ℝ × ℍ} (hA' : ContDiff ℝ ∞ A') (hu : IsSmoothUnitaryOn u univ)
    (h : ∀ y, A y = gaugeTransform Frame.flat u (pullbackPotential A' (similarityMap w) fun _ => w.2.1 • leftRightMulCLM w.2.2 1) y) (x y : RealFourSpace) :
    segmentParallelTransport A x y = u y * segmentParallelTransport A' (similarityMap w x) (similarityMap w y) * star (u x) := by
  rw [segmentParallelTransport_gaugeTransform isOpen_univ convex_univ (contDiffOn_and_fieldStrength_pullbackPotential_affine w.1 (w.2.1 • leftRightMulCLM w.2.2 1) hA').1 hu
    (fun z _ => h z) (mem_univ x) (mem_univ y), ((Fact.out : SegmentParallelTransportProperties) r s).2.1]
  rfl

theorem antiSelfDualEnergyDensity_gaugeTransform [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] {U : Set RealFourSpace} {e : Frame}
    (he : e.IsSmoothOn U) {A A' : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hA' : ContDiffOn ℝ ∞ A' U) (hg : IsSmoothUnitaryOn g U)
    (h : EqOn A (gaugeTransform e g A') U) {x : RealFourSpace} (hx : x ∈ U) : antiSelfDualEnergyDensity e A x = antiSelfDualEnergyDensity e A' x := by
  have G := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary
  have := ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (A := A) G.1 hA' (fun z hz => by rw [G.2]; exact h hz) x hx).2.2.2.2.2.1
  simp only [antiSelfDualEnergyDensity, this, id]

theorem chiralOperator_gaugeTransform [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {U : Set RealFourSpace} {e : Frame}
    (he : e.IsSmoothOn U) {A A' : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hA' : ContDiffOn ℝ ∞ A' U) (hg : IsSmoothUnitaryOn g U)
    (h : EqOn A (gaugeTransform e g A') U) {Φ Φ' : RealFourSpace → V} (hΦ' : ContDiffOn ℝ ∞ Φ' U)
    (hΦ : ∀ x ∈ U, Φ x = P.groupAction (g x) (Φ' x)) {x : RealFourSpace} (hx : x ∈ U) :
    P.chiralOperator e A Φ x = P.groupAction (g x) (P.chiralOperator e A' Φ' x) := by
  have G := (Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg.contDiffOn hg.mem_unitary
  have := (((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (A := A) (Φ := Φ) hP G.1 hA' hΦ' (fun z hz => by rw [G.2]; exact h hz)).1
    (fun z hz => by simp [QuaternionicRepresentation.positiveAction, hP.quaternionMul_one, hΦ z hz]) x hx).1
  simpa [QuaternionicRepresentation.negativeAction, hP.quaternionMul_one] using this

theorem antiSelfDualEnergyDensity_similarityMap_gaugeTransform [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] {A A' : GaugePotential r s} {u : RealFourSpace → GaugeAmbientAlgebra r s}
    {w : RealFourSpace × ℝ × ℍ} (hw : IsSimilarityParameter w) (hA' : ContDiff ℝ ∞ A') (hu : IsSmoothUnitaryOn u univ)
    (h : ∀ y, A y = gaugeTransform Frame.flat u (pullbackPotential A' (similarityMap w) fun _ => w.2.1 • leftRightMulCLM w.2.2 1) y) (x : RealFourSpace) :
    antiSelfDualEnergyDensity Frame.flat A x = w.2.1 ^ 4 * antiSelfDualEnergyDensity Frame.flat A' (similarityMap w x) := by
  obtain ⟨s1, s2⟩ := contDiffOn_and_fieldStrength_pullbackPotential_affine w.1 (w.2.1 • ContinuousLinearMap.id ℝ RealFourSpace) hA'
  set A2 := pullbackPotential A' (fun y => w.1 + (w.2.1 • ContinuousLinearMap.id ℝ RealFourSpace) y)
    fun _ => w.2.1 • ContinuousLinearMap.id ℝ RealFourSpace with hA2
  have hO : ∀ x, SpinGaugeMonoid.frameChange (fun y => ((star w.2.2, 1, u y) : SpinGaugeMonoid r s)) x = leftRightMulCLM w.2.2 1 := fun x => by
    simp [SpinGaugeMonoid.frameChange]
  have T : IsTransition Frame.flat univ Frame.flat univ (leftRightMulCLM w.2.2 1)
      (fun y => ((star w.2.2, 1, u y) : SpinGaugeMonoid r s)) := by
    refine ⟨⟨flat_isSmoothOn isOpen_univ, flat_isSmoothOn isOpen_univ, (leftRightMulCLM w.2.2 1).contDiff.contDiffOn, mapsTo_univ _ _,
      fun x _ v => by rw [hO]; exact norm_leftRightMulCLM_apply hw.2 quaternion_norm_one v, fun x _ => by
        rw [hO, ContinuousLinearMap.fderiv]; rfl⟩,
      contDiffOn_const.prodMk (contDiffOn_const.prodMk hu.contDiffOn), fun x hx => ?_⟩
    have := Unitary.mem_iff.1 (hu.mem_unitary x hx)
    rw [Unitary.mem_iff]
    constructor <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [this.1, this.2, star_mul_self_of_norm_eq_one hw.2, mul_star_self_of_norm_eq_one hw.2]
  have e : (pullbackPotential A' (similarityMap w) fun _ => w.2.1 • leftRightMulCLM w.2.2 1) = pullbackPotential A2 (leftRightMulCLM w.2.2 1)
      (SpinGaugeMonoid.frameChange fun y => ((star w.2.2, 1, u y) : SpinGaugeMonoid r s)) := by
    funext y
    ext1 i
    simp [pullbackPotential, hA2, hO, similarityMap, smul_smul, ite_smul, mul_comm]
  have := ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (A := A) T s1 (fun z _ => by rw [h, e]; rfl) x trivial).2.2.2.2.2.1
  have e2 : fieldStrength Frame.flat A2 (leftRightMulCLM w.2.2 1 x) = w.2.1 ^ 2 • fieldStrength Frame.flat A' (similarityMap w x) := by
    ext1 i
    ext1 j
    rw [s2]
    simp [matrixEntry, similarityMap, ite_smul, sq]
  simp only [antiSelfDualEnergyDensity, this]
  simp only [antiSelfDualFieldStrength, e2, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem sum_sq_eq_norm_sq (x : RealFourSpace) : ∑ m, x m ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem sum_sq_firstMoment_comp_isometry {ι : Type} [Fintype ι] (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ x, ‖O x‖ = ‖x‖) (b en : RealFourSpace → ℝ)
    (R : RealFourSpace → RealFourSpace) (hi : Integrable fun x => (b x * en x) • R x) (p : ι → Prop) (hp : DecidablePred p)
    (c : ι → ℝ) (a : ι → RealFourSpace) :
    ∑ m, ((∫ x, b x * O (R x) m * en x) + ∑ j, if p j then c j * (b (a j) * O (R (a j)) m) else 0) ^ 2 =
    ∑ m, ((∫ x, b x * R x m * en x) + ∑ j, if p j then c j * (b (a j) * R (a j) m) else 0) ^ 2 := by
  have key : ∀ (L : RealFourSpace →L[ℝ] RealFourSpace) (m : Fin 4),
      ((∫ x, b x * L (R x) m * en x) + ∑ j, if p j then c j * (b (a j) * L (R (a j)) m) else 0) =
      L ((∫ x, (b x * en x) • R x) + ∑ j, if p j then (c j * b (a j)) • R (a j) else 0) m := by
    intro L m
    have h1 := (piLpProj ℝ m ∘L L).integral_comp_comm hi
    have h2 : ∀ v, L v m = (piLpProj ℝ m ∘L L) v := fun _ => rfl
    simp only [h2]
    rw [map_add, ← h1, map_sum]
    congr 1
    · congr 1; funext x; rw [map_smul, smul_eq_mul]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [map_smul, smul_eq_mul]; ring
      · rw [map_zero]
  have k2 := key (ContinuousLinearMap.id ℝ RealFourSpace)
  simp only [ContinuousLinearMap.id_apply] at k2
  simp only [key, k2, sum_sq_eq_norm_sq, hO]

theorem continuous_unitBallBump : Continuous unitBallBump := by
  unfold unitBallBump smoothStepDown
  exact Real.smoothTransition.continuous.comp (by fun_prop)

theorem unitBallBump_eq_zero_of_two_le_norm {x : RealFourSpace} (hx : 2 ≤ ‖x‖) : unitBallBump x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  nlinarith

theorem integrable_unitBallBump_mul_smul_rescaled [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) {en : RealFourSpace → ℝ} (hen : Continuous en)
    (y : RealFourSpace) (lam : ℝ) : Integrable fun x => (unitBallBump (lam⁻¹ • (leftRightMulCLM p q).inverse (x - y)) * en x) •
      (lam⁻¹ • (leftRightMulCLM p q).inverse (x - y)) := by
  rcases eq_or_ne lam 0 with rfl | h0
  · simp
  have hinv : ∀ v, ‖(leftRightMulCLM p q).inverse v‖ = ‖v‖ := fun v => by
    have hI : (leftRightMulCLM p q).IsInvertible := ⟨smulLeftRightMulEquiv one_ne_zero hp hq, by ext1 x; simp [smulLeftRightMulEquiv_apply]⟩
    rw [← norm_leftRightMulCLM_apply hp hq, hI.self_apply_inverse]
  have := continuous_unitBallBump
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (isCompact_closedBall y (2 * |lam|)) fun x hx => ?_
  rw [unitBallBump_eq_zero_of_two_le_norm, zero_mul, zero_smul]
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  rw [norm_smul, hinv, norm_inv, Real.norm_eq_abs, ← div_eq_inv_mul, le_div_iff₀ (abs_pos.2 h0)]
  exact hx.le

end GaugeSimilarityInvariance
end MonopoleEquations
