import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RescaledHolomorphicChart
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem isSmoothNear_of_eqOn {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f g : A → B} {U : Set A} {x : A} (hU : IsOpen U) (hx : x ∈ U)
    (h : EqOn f g U) (hg : IsSmoothNear g x) : IsSmoothNear f x := by
  have hev : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  filter_upwards [hg, hev] with y hy hyU
  exact hy.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hyU) h)

theorem iteratedFDeriv_eq_zero_of_eqOn_zero {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f : A → B} {U : Set A} {x : A} (hU : IsOpen U) (hx : x ∈ U)
    (h : ∀ y ∈ U, f y = 0) (j : ℕ) : iteratedFDeriv ℝ j f x = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ => (0 : B) := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  rw [(h1.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

theorem isSmoothNear_const {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (b : B) (x : A) : IsSmoothNear (fun _ : A => b) x :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

def rescaledChart (u : ComplexTwoSpace) (ρ : ℝ) (p : ComplexTwoSpace) : ComplexTwoSpace := u + (ρ : ℂ) • p

theorem rescaledChart_eq_add_smul (u : ComplexTwoSpace) (ρ : ℝ) : rescaledChart u ρ = fun p => u + ρ • p := by
  funext p; simp [rescaledChart, Complex.coe_smul]

theorem hasFDerivAt_rescaledChart (u : ComplexTwoSpace) (ρ : ℝ) (p : ComplexTwoSpace) :
    HasFDerivAt (rescaledChart u ρ) ((ρ : ℂ) • ContinuousLinearMap.id ℂ ComplexTwoSpace) p := by
  exact ((hasFDerivAt_id (𝕜 := ℂ) p).const_smul (ρ : ℂ)).const_add u

theorem analyticAt_rescaledChart (u : ComplexTwoSpace) (ρ : ℝ) (p : ComplexTwoSpace) : AnalyticAt ℂ (rescaledChart u ρ) p := by
  unfold rescaledChart; fun_prop

theorem complexDerivDet_rescaledChart (u : ComplexTwoSpace) (ρ : ℝ) (p : ComplexTwoSpace) : complexDerivDet (rescaledChart u ρ) p = (ρ : ℂ) ^ 2 := by
  simp [complexDerivDet, (hasFDerivAt_rescaledChart u ρ p).fderiv, sq]

theorem isHolomorphicWithSignAt_rescaledChart (u : ComplexTwoSpace) {ρ : ℝ} (hρ : ρ ≠ 0) (p : ComplexTwoSpace) : BubbleGluing.IsHolomorphicWithSignAt (rescaledChart u ρ) 1 p :=
  Or.inl ⟨rfl, analyticAt_rescaledChart u ρ p, by rw [complexDerivDet_rescaledChart]; exact pow_ne_zero _ (by exact_mod_cast hρ)⟩

theorem fderiv_rescaledChart (u : ComplexTwoSpace) (ρ : ℝ) (p : ComplexTwoSpace) : fderiv ℝ (rescaledChart u ρ) p = ρ • ContinuousLinearMap.id ℝ ComplexTwoSpace := by
  rw [rescaledChart_eq_add_smul]
  exact (((hasFDerivAt_id (𝕜 := ℝ) p).const_smul ρ).const_add u).fderiv

theorem rescaledChart_zero (u : ComplexTwoSpace) (ρ : ℝ) : rescaledChart u ρ 0 = u := by simp [rescaledChart]

end MonopoleEquations.RescaledHolomorphicChart

namespace MonopoleEquations.RescaledHolomorphicChart
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace [Fact OrthogonalComplexStructureFacts] (p : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace p) = p := by
  obtain ⟨e, he, he'⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have : e.symm (e p) = p := e.symm_apply_apply p
  rwa [he, he'] at this

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] (y : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair y) = y := by
  obtain ⟨e, he, he'⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have : e (e.symm y) = y := e.apply_symm_apply y
  rwa [he, he'] at this

theorem rescaledChart_injective {u : ComplexTwoSpace} {ρ : ℝ} (hρ : ρ ≠ 0) : Function.Injective (rescaledChart u ρ) := by
  intro p q h
  rw [rescaledChart_eq_add_smul] at h
  exact smul_right_injective ComplexTwoSpace hρ (add_left_cancel h)

theorem injective_realMapOfComplexPairMap_rescaledChart [Fact OrthogonalComplexStructureFacts] {u : ComplexTwoSpace} {ρ : ℝ} (hρ : ρ ≠ 0) : Function.Injective (realMapOfComplexPairMap (rescaledChart u ρ)) := by
  intro a b h
  have h1 : realFourSpaceToComplexPair (complexPairToRealFourSpace (rescaledChart u ρ (realFourSpaceToComplexPair a))) = realFourSpaceToComplexPair (complexPairToRealFourSpace (rescaledChart u ρ (realFourSpaceToComplexPair b))) := congrArg realFourSpaceToComplexPair h
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace] at h1
  have h2 := congrArg complexPairToRealFourSpace (rescaledChart_injective hρ h1)
  rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair, complexPairToRealFourSpace_realFourSpaceToComplexPair] at h2

theorem multiplicityLe_one_rescaledChart [Fact OrthogonalComplexStructureFacts] {u : ComplexTwoSpace} {ρ : ℝ} (hρ : ρ ≠ 0) (S : Set RealFourSpace) : MultiplicityLe (realMapOfComplexPairMap (rescaledChart u ρ)) S 1 := by
  intro y
  rw [Nat.cast_one, Set.encard_le_one_iff]
  intro a b ha hb
  exact injective_realMapOfComplexPairMap_rescaledChart hρ (ha.2.trans hb.2.symm)

theorem isControlledHolomorphicChart_rescaledChart_of_bounds [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] (c : ConstantChoice) (L : ℝ) (u : ComplexTwoSpace) (ρ C : ℝ) (hρ : ρ ≠ 0)
    (hC : 1 ≤ C) (hb1 : 0 < errorZoneDepth L)
    (hreg : ∀ x ∈ ball (0 : RealFourSpace) 1, rescaledChart u ρ (realFourSpaceToComplexPair x) ∈ c.enlargedRegion (scaleParameter c L))
    (hlamle : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ D, c.depth D (rescaledChart u ρ (realFourSpaceToComplexPair x)) ≤ 2 * errorZoneDepth L)
    (hsm : ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (c.potential (scaleParameter c L)) (rescaledChart u ρ (realFourSpaceToComplexPair x)))
    (hbd : ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (volumeFormPullback (c.potential (scaleParameter c L)) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) x ∧
      ∀ j ≤ 16, ‖iteratedFDeriv ℝ j (volumeFormPullback (c.potential (scaleParameter c L)) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) x‖ ≤ C)
    (hpos : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) x v, v⟫)
    (hlam : ∀ D, ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (logDepth c D ∘ realMapOfComplexPairMap (rescaledChart u ρ)) x ∧
      ‖fderiv ℝ (logDepth c D ∘ realMapOfComplexPairMap (rescaledChart u ρ)) x‖ ≤ 1 / 10 ^ 5 ∧
      ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun y => logDepth c D (realMapOfComplexPairMap (rescaledChart u ρ) y) - logDepth c D (complexPairToRealFourSpace u)) x‖ ≤ C)
    (hprod : 1 ≤ ∏ D, (c.lengthOffset + c.depth D u)) :
    IsControlledHolomorphicChart c L u (rescaledChart u ρ) C 0 := by
  have hLj : LogAbsDetFDerivPullbackProperties := Fact.out
  have hLev : ComplexSecondDerivCalculus := Fact.out
  set Φ := rescaledChart u ρ with hΦ
  have hreal : ∀ y, realMapOfComplexPairMap Φ y = complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair y)) := fun y => rfl
  have hbp : ∀ y ∈ ball (0 : RealFourSpace) 1, ∀ D, c.modelBlendWeight L D (realMapOfComplexPairMap Φ y) = 0 := by
    intro y hy D
    simp only [ConstantChoice.modelBlendWeight, hreal, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    apply Real.smoothTransition.zero_of_nonpos
    have h1 := hlamle y hy D
    have h2 : c.depth D (Φ (realFourSpaceToComplexPair y)) / errorZoneDepth L ≤ 2 := (div_le_iff₀ hb1).2 h1
    linarith
  have hth : ∀ y ∈ ball (0 : RealFourSpace) 1, c.gluedStructureMap L (realMapOfComplexPairMap Φ y) = 1 := by
    intro y hy; simp [ConstantChoice.gluedStructureMap, hbp y hy]
  have hHC : ∀ y ∈ ball (0 : RealFourSpace) 1, c.gluedMetricOperator L (realMapOfComplexPairMap Φ y) = complexSecondDeriv (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap Φ y) := by
    intro y hy; simp [ConstantChoice.gluedMetricOperator, hbp y hy]
  have hfC : ∀ y ∈ ball (0 : RealFourSpace) 1, c.gluedLogVolume L (realMapOfComplexPairMap Φ y) = potentialLogVolume (c.potentialOnRealFourSpace L) (realMapOfComplexPairMap Φ y) := by
    intro y hy; simp [ConstantChoice.gluedLogVolume, hbp y hy]
  have hinv : ∀ y, (fderiv ℝ (realMapOfComplexPairMap Φ) y).IsInvertible := by
    intro y
    have := (hLj.isSmoothNear_of_isSmoothLocalDiffeomorphAt Φ (realFourSpaceToComplexPair y) (hLj.isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Φ 1 (realFourSpaceToComplexPair y) (isHolomorphicWithSignAt_rescaledChart u hρ _)).1).2.2
    rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this
  have hHP : ∀ y ∈ ball (0 : RealFourSpace) 1, complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y ∈ posDefComplexLinearOperators := by
    intro y hy
    refine ((hLj.mem_posDefComplexLinearOperators_iff _ y (hbd y hy).1).1).1 fun v hv => ?_
    have h1 := hpos y hy v
    have h2 : 0 < C⁻¹ * ‖v‖ ^ 2 := by
      have : 0 < ‖v‖ := norm_pos_iff.2 hv
      positivity
    linarith
  have hlp : ∀ y ∈ ball (0 : RealFourSpace) 1,
      complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y = adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) y) (complexSecondDeriv (c.potential (scaleParameter c L) ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ y)) ∧
      potentialLogVolume (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y = potentialLogVolume (c.potential (scaleParameter c L) ∘ realFourSpaceToComplexPair) (realMapOfComplexPairMap Φ y) := by
    intro y hy
    have hl := hLj.complexSecondDeriv_pullbackPotential (c.potential (scaleParameter c L)) Φ 1 (realFourSpaceToComplexPair y) (isHolomorphicWithSignAt_rescaledChart u hρ _) (hsm y hy)
    rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hl
    refine ⟨hl.2.1, hl.2.2.2.2 (hl.2.2.2.1.1 (hHP y hy))⟩
  refine ⟨rescaledChart_zero u ρ, fun x hx => ⟨analyticAt_rescaledChart u ρ _, ?_, hreg x hx⟩, hbd, hpos, hlam,
    ⟨1, multiplicityLe_one_rescaledChart hρ _, ?_⟩, ?_⟩
  · rw [complexDerivDet_rescaledChart]; exact pow_ne_zero _ (by exact_mod_cast hρ)
  · push_cast; exact one_le_mul_of_one_le_of_one_le hC hprod
  intro x hx θ' H'
  have hθ : ∀ y ∈ ball (0 : RealFourSpace) 1, θ' y = 1 := by
    intro y hy
    show (fderiv ℝ (realMapOfComplexPairMap Φ) y).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ y) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) y = 1
    rw [hth y hy]
    show (fderiv ℝ (realMapOfComplexPairMap Φ) y).inverse ∘L (ContinuousLinearMap.id ℝ RealFourSpace ∘L fderiv ℝ (realMapOfComplexPairMap Φ) y) = 1
    rw [ContinuousLinearMap.id_comp, (hinv y).inverse_comp_self]; rfl
  have hH : ∀ y ∈ ball (0 : RealFourSpace) 1, H' y = complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y := by
    intro y hy
    show adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) y) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ y)) = _
    rw [hHC y hy, (hlp y hy).1]; rfl
  have hf : ∀ y ∈ ball (0 : RealFourSpace) 1, c.gluedLogVolume L (realMapOfComplexPairMap Φ y) = potentialLogVolume (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y := by
    intro y hy
    rw [hfC y hy, (hlp y hy).2]; rfl
  refine ⟨isSmoothNear_of_eqOn isOpen_ball hx hθ (isSmoothNear_const 1 x), isSmoothNear_of_eqOn isOpen_ball hx hH
    (hLev.isSmoothNear_complexSecondDeriv (hbd x hx).1), isSmoothNear_of_eqOn isOpen_ball hx (fun y hy => hf y hy)
    ((hLj.mem_posDefComplexLinearOperators_iff _ x (hbd x hx).1).2 (hHP x hx)).2.2, fun j _ => ⟨?_, ?_, ?_⟩⟩
  · rw [iteratedFDeriv_eq_zero_of_eqOn_zero isOpen_ball hx (fun y hy => by simp [hθ y hy]) j]; simp
  · rw [iteratedFDeriv_eq_zero_of_eqOn_zero isOpen_ball hx (fun y hy => by simp [hH y hy]) j]; simp
  · rw [iteratedFDeriv_eq_zero_of_eqOn_zero isOpen_ball hx (fun y hy => by simp [hf y hy]) j]; simp

end MonopoleEquations.RescaledHolomorphicChart
