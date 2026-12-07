import MonopoleEquations.ThinTubeGluing.GaugeTransformEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GaugeTransformEquivariance

theorem groupAction_positiveAction_of_mul_eq {q₁ : ℍ} {a h h' γ b : GaugeAmbientAlgebra 2 2} (hγa : bifundamentalDoubletFirstRep.groupAction γ = 1)
    (hab : a * h = γ * (h' * b)) (w : MatterSpace) (q₂ : ℍ) :
    bifundamentalDoubletFirstRep.groupAction a (bifundamentalDoubletFirstRep.positiveAction (q₁, q₂, h) w) = bifundamentalDoubletFirstRep.positiveAction (q₁, q₂, h') (bifundamentalDoubletFirstRep.groupAction b w) := by
  have V := DeformationOperatorStructure.bifundamentalDoubletFirstRep_isQuaternionicUnitary
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction a) (bifundamentalDoubletFirstRep.quaternionMul q₁), V.groupAction_commute_quaternionMul,
    ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction a), ← V.groupAction_mul, hab,
    V.groupAction_mul, V.groupAction_mul, hγa]
  rfl

theorem fieldGaugeTransform_equivariant [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {q₁ q₂ : ℍ}
    {c : RealFourSpace → FieldSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {h h' γ : GaugeAmbientAlgebra 2 2}
    (htr : IsTransition e U e U ψ (fun _ => ((q₁, q₂, (1 : GaugeAmbientAlgebra 2 2)) : SpinGaugeMonoid 2 2)))
    (hc : ContDiffOn ℝ ∞ c U) (hcx : ∀ x ∈ U, c x = fieldSymmetryAction (q₁, q₂, h) (c (ψ x)))
    (hg : IsSmoothUnitaryOn g U) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hh' : h' ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hγ : γ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hγ1 : InfinitesimalGaugeAlgebra.adjointAction γ = 1) (hγa : bifundamentalDoubletFirstRep.groupAction γ = 1)
    (hgx : ∀ x ∈ U, g x * h = γ * (h' * g (ψ x))) :
    ∀ x ∈ U, fieldGaugeTransform e g c x = fieldSymmetryAction (q₁, q₂, h') (fieldGaugeTransform e g c (ψ x)) := by
  intro x hx
  have hI : e.IsLocalIsometry U e U ψ (fun _ => leftRightMulCLM (star q₁) (star q₂)) := htr.isLocalIsometry
  have hA : ContDiffOn ℝ ∞ (potentialPart c) U := (WithLp.fstL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hAx : ∀ x ∈ U, potentialPart c x = pullbackTensorMap (leftRightMulCLM (star q₁) (star q₂)) (InfinitesimalGaugeAlgebra.adjointAction h) (potentialPart c (ψ x)) := by
    intro y hy
    show (c y).fst = _
    rw [hcx y hy]; rfl
  refine fieldSpace_ext ?_ ?_
  · show gaugeTransform e g (potentialPart c) x = _
    rw [fieldSymmetryAction_fst]
    exact gaugeTransform_equivariant hI hA hAx hg hh hh' hγ hγ1 hgx x hx
  · show bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd = _
    rw [fieldSymmetryAction_snd, hcx x hx, fieldSymmetryAction_snd]
    exact groupAction_positiveAction_of_mul_eq hγa (hgx x hx) _ _

end GaugeTransformEquivariance

open GaugeTransformEquivariance in
theorem deckEquivariantGaugeProperties_holds [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] : DeckEquivariantGaugeProperties := by
  intro L ρ e N hB h hh c hc hcX h' hh' g hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGam⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have AA := (Fact.out : FrameChangeActionProperties)
  have act1 : ∀ v, fieldSymmetryAction 1 v = v := AA.2.1
  obtain ⟨γ, hγ, γ', hγ', hgg⟩ := hG.exists_kernel_intertwining
  have hz := hB.isTransition_screw.isLocalIsometry.mapsTo
  have hm := hB.isTransition_translation.isLocalIsometry.mapsTo
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    constructor
    · exact fieldGaugeTransform_equivariant hB.isTransition_screw hc (fun y hy => (hcX y hy).1) hG.isSmoothUnitaryOn hh hh' hγ.1 (hGam.2.2 γ hγ).2.2.1
        hγ.2 (fun y hy => by rw [(hgg y hy).1, mul_assoc]) x hx
    · have := fieldGaugeTransform_equivariant (q₁ := 1) (q₂ := 1) (h := 1) (h' := 1) hB.isTransition_translation hc
        (fun y hy => by rw [show ((1 : ℍ), (1 : ℍ), (1 : GaugeAmbientAlgebra 2 2)) = (1 : SpinGaugeMonoid 2 2) from rfl, act1];
                        exact (hcX y hy).2) hG.isSmoothUnitaryOn (one_mem _) (one_mem _) hγ'.1
        (hGam.2.2 γ' hγ').2.2.1 hγ'.2 (fun y hy => by rw [(hgg y hy).2, one_mul, mul_one]) x hx
      rw [this, show ((1 : ℍ), (1 : ℍ), (1 : GaugeAmbientAlgebra 2 2)) = (1 : SpinGaugeMonoid 2 2) from rfl, act1]
  · refine ⟨isSmoothUnitaryOn_star hG.isSmoothUnitaryOn, star γ, (hGam.2.2 γ hγ).1, star γ', (hGam.2.2 γ' hγ').1,
      fun x hx => ⟨?_, ?_⟩⟩
    · have hu : star (g x) * g x = 1 := Unitary.star_mul_self_of_mem (hG.isSmoothUnitaryOn.mem_unitary x hx)
      have hv : g (L.screwMotion x) * star (g (L.screwMotion x)) = 1 :=
        Unitary.mul_star_self_of_mem (hG.isSmoothUnitaryOn.mem_unitary _ (hz hx))
      have hγγ : star γ * γ = 1 := Unitary.star_mul_self_of_mem hγ.1
      have hcs : star (g x) * star γ = star γ * star (g x) :=
        ((hGam.2.2 _ (hGam.2.2 γ hγ).1).2.1 (star (g x))).symm
      have key : γ * h' = g x * h * star (g (L.screwMotion x)) := by
        rw [(hgg x hx).1, mul_assoc (γ * h'), hv, mul_one]
      calc star (g x) * h' = star (g x) * (star γ * γ) * h' := by rw [hγγ, mul_one]
        _ = (star (g x) * star γ) * (γ * h') := by simp only [mul_assoc]
        _ = star γ * (star (g x) * g x) * h * star (g (L.screwMotion x)) := by
          rw [hcs, key]; simp only [mul_assoc]
        _ = star γ * h * star (g (L.screwMotion x)) := by rw [hu, mul_one]
    · rw [(hgg x hx).2, star_mul]
      exact ((hGam.2.2 _ (hGam.2.2 γ' hγ').1).2.1 _).symm
  · intro h'' g' hG'
    obtain ⟨δ, hδ, δ', hδ', hgg'⟩ := hG'.exists_kernel_intertwining
    have cγ : ∀ a, γ * a = a * γ := (hGam.2.2 γ hγ).2.1
    have cγ' : ∀ a, γ' * a = a * γ' := (hGam.2.2 γ' hγ').2.1
    refine ⟨isSmoothUnitaryOn_mul hG'.isSmoothUnitaryOn hG.isSmoothUnitaryOn, δ * γ, ((hGam.2.2 δ hδ).2.2.2.2.1 γ hγ).1,
      δ' * γ', ((hGam.2.2 δ' hδ').2.2.2.2.1 γ' hγ').1, fun x hx => ⟨?_, ?_⟩⟩
    · calc g' x * g x * h = g' x * (g x * h) := mul_assoc _ _ _
        _ = g' x * (γ * h' * g (L.screwMotion x)) := by rw [(hgg x hx).1]
        _ = γ * (g' x * h') * g (L.screwMotion x) := by
          rw [← mul_assoc, ← mul_assoc, ← cγ (g' x)]; simp only [mul_assoc]
        _ = γ * (δ * h'' * g' (L.screwMotion x)) * g (L.screwMotion x) := by rw [(hgg' x hx).1]
        _ = δ * γ * h'' * (g' (L.screwMotion x) * g (L.screwMotion x)) := by
          simp only [mul_assoc]; rw [← mul_assoc γ δ, cγ δ, mul_assoc]
    · rw [(hgg x hx).2, (hgg' x hx).2]
      simp only [mul_assoc]
      rw [← mul_assoc (g' (L.translation x)) γ', ← cγ' (g' (L.translation x)), mul_assoc]

instance instFactEquivariantGauge
    [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] : Fact DeckEquivariantGaugeProperties :=
  ⟨deckEquivariantGaugeProperties_holds⟩

end MonopoleEquations
