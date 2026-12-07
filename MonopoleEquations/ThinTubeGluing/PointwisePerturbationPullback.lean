import MonopoleEquations.ThinTubeGluing.PushedPerturbation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

theorem continuousSMul_equationSpace : ContinuousSMul ℝ EquationSpace := IsBoundedSMul.continuousSMul
theorem continuousSMul_matterSpace : ContinuousSMul ℝ MatterSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace continuousSMul_matterSpace

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B}
  {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact FrameChangeActionProperties] [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact FieldEquationTransitionCovariance]
  [Fact RightHandSideProperties]

theorem exists_pointwisePerturbation_pullback_eq (hB : B.HasDiagonalTransitions) (R₁ R₂ : ℝ) (Nz : ℂ → MatterSpace → EquationSpace) (h1 : 1 ≤ R₁) (h2 : R₂ < ρ)
    (hN : AnnularEquivariantPerturbation R₁ R₂ Nz) : ∃ Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace),
    (∀ N₀, IsEquivariantPointwisePerturbation B (fun _ => N₀) → IsEquivariantPointwisePerturbation B fun t => N₀ + t • Xp) ∧ IsEquivariantPointwisePerturbation B (fun _ => Xp) ∧
    (∀ x ∈ tube ρ, T.pullbackPerturbation Xp x = rhsFromZetaFrame Nz x) ∧ ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v,
      ((10 ≤ ‖v‖ ∨ T.radius ((𝒜.chart a).symm y) ≤ R₁ ∨ R₂ ≤ T.radius ((𝒜.chart a).symm y)) → Xp a y v = 0) ∧
      ∀ om : ℝ → ℝ, (∀ t, 0 ≤ om t) → JetBoundedBy 1 (fun z => om ‖z‖) Nz →
        ‖Xp a y v‖ ≤ om (T.radius ((𝒜.chart a).symm y)) ∧ ‖fderiv ℝ (Xp a y) v‖ ≤ om (T.radius ((𝒜.chart a).symm y)) := by
  have ht := (Fact.out : TubeChartRadiusProperties) X 𝒜 B M Ω L ρ T hB
  obtain ⟨hQc, -, hvan, hbg, hb0, hb1, -⟩ := (Fact.out : RightHandSideProperties).1 R₁ R₂ Nz h1 hN
  have hQ : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) := by simpa using hbg L ρ branchedCoverMetric.orthonormalFrame 0 ((Fact.out : OrthonormalFrameIsTubeBackground) L ρ)
  have hu := ((Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B M Ω L ρ T hB).1
  obtain ⟨val, none, hP⟩ := pushedPerturbation_spec T hB (rhsFromZetaFrame Nz) hQc hQ R₂ h2 hu
    (fun x v h => hvan x v (Or.inr (Or.inl h)))
  have val' : ∀ {a y x W k}, LiftAtPreimage T a y x W k → pushForward T 0 (rhsTransportedByLift (rhsFromZetaFrame Nz)) a y = rhsTransportedByLift (rhsFromZetaFrame Nz) (k x) x :=
    fun h => val h
  have none' : ∀ {a y}, ¬ (∃ x W k, LiftAtPreimage T a y x W k) → pushForward T 0 (rhsTransportedByLift (rhsFromZetaFrame Nz)) a y = 0 := fun h => none h
  refine ⟨fun a y => pushForward T 0 (rhsTransportedByLift (rhsFromZetaFrame Nz)) a y, fun N₀ hN₀ => ?_, hP, fun x hx => ?_, fun a y hy v => ?_⟩
  · refine ⟨⟨fun a => ?_, fun t a b x hx v => ?_⟩, fun t a x hx g hg v => ?_⟩
    · have e1 := hN₀.isSmoothFibreMapFamily.contDiffOn a
      have e2 := hP.isSmoothFibreMapFamily.contDiffOn a
      exact (e1.add (contDiff_fst.contDiffOn.smul e2)).congr fun z _ => rfl
    · simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
      rw [hN₀.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v, hP.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v]
    · simp only [Pi.add_apply, Pi.smul_apply]
      rw [hN₀.apply_groupAction_eq t a x hx g hg v, hP.apply_groupAction_eq t a x hx g hg v, gaugeToFibreAlgebra_actOnEquation_eq, gaugeToFibreAlgebra_actOnEquation_eq, gaugeToFibreAlgebra_actOnEquation_eq, map_add, map_smul]
  · obtain ⟨W, h⟩ := liftAtPreimage_chosenLift T hB hx
    funext v
    simp only [TubeCoveringChart.pullbackPerturbation]
    rw [val' h]; simp only [rhsTransportedByLift]
    rw [← positiveAction_mul_apply, mul_star_self_of_mem_unitary h.mem_unitary, positiveAction_one, ContinuousLinearMap.one_apply,
      ← equationSymmetryAction_mul_apply h.mem_unitary (star_mem_unitary_spinGaugeMonoid h.mem_unitary), mul_star_self_of_mem_unitary h.mem_unitary, equationSymmetryAction_one_apply]
  · beta_reduce
    by_cases hd : ∃ x W k, LiftAtPreimage T a y x W k
    · obtain ⟨x, W, k, h⟩ := hd
      have hs : T.radius ((𝒜.chart a).symm y) = threeHalvesRadius x := by rw [h.chart_symm_eq, ht.1 x h.mem_tube]
      rw [val' h, hs]
      refine ⟨fun hc => ?_, fun om hom hZ => ?_⟩
      · simp only [rhsTransportedByLift]
        rw [hvan x _ ?_, map_zero]
        rcases hc with hc | hc | hc
        · exact Or.inr (Or.inr (by rwa [norm_positiveAction h.mem_unitary]))
        · exact Or.inl hc
        · exact Or.inr (Or.inl hc)
      · have hZ0 : JetBoundedBy 0 (fun z => om ‖z‖) Nz := fun z w j hj => hZ z w j (le_trans hj (Nat.zero_le 1))
        refine ⟨?_, ?_⟩
        · simp only [rhsTransportedByLift]; rw [norm_equationSymmetryAction (star_mem_unitary_spinGaugeMonoid h.mem_unitary)]; exact hb0 _ hZ0 x _
        · have hdiff : DifferentiableAt ℝ (rhsFromZetaFrame Nz x) (bifundamentalDoubletFirstRep.positiveAction (k x) v) :=
            ((hQc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
          have hF : HasFDerivAt (rhsTransportedByLift (rhsFromZetaFrame Nz) (k x) x) ((equationSymmetryAction (star (k x))).comp
              ((fderiv ℝ (rhsFromZetaFrame Nz x) (bifundamentalDoubletFirstRep.positiveAction (k x) v)).comp (bifundamentalDoubletFirstRep.positiveAction (k x)))) v :=
            (equationSymmetryAction (star (k x))).hasFDerivAt.comp v (hdiff.hasFDerivAt.comp v (bifundamentalDoubletFirstRep.positiveAction (k x)).hasFDerivAt)
          rw [hF.fderiv]
          have n1 : ‖equationSymmetryAction (star (k x))‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            fun w => by rw [norm_equationSymmetryAction (star_mem_unitary_spinGaugeMonoid h.mem_unitary), one_mul]
          have n2 : ‖bifundamentalDoubletFirstRep.positiveAction (k x)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            fun w => by rw [norm_positiveAction h.mem_unitary, one_mul]
          have n3 := hb1 _ hZ x (bifundamentalDoubletFirstRep.positiveAction (k x) v)
          calc _ ≤ ‖equationSymmetryAction (star (k x))‖ * (‖fderiv ℝ (rhsFromZetaFrame Nz x) (bifundamentalDoubletFirstRep.positiveAction (k x) v)‖ * ‖bifundamentalDoubletFirstRep.positiveAction (k x)‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
            _ ≤ 1 * (‖fderiv ℝ (rhsFromZetaFrame Nz x) (bifundamentalDoubletFirstRep.positiveAction (k x) v)‖ * 1) :=
                mul_le_mul n1 (mul_le_mul_of_nonneg_left n2 (norm_nonneg _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
            _ ≤ om (threeHalvesRadius x) := by rw [one_mul, mul_one]; exact n3
    · rw [none' hd]
      refine ⟨fun _ => rfl, fun om hom _ => ⟨by simpa using hom _, ?_⟩⟩
      show ‖fderiv ℝ (fun _ : RepresentationSpace => (0 : EquationSpace)) v‖ ≤ _
      rw [fderiv_const_apply, norm_zero]; exact hom _
end

end MonopoleEquations.CoveringPushforward
