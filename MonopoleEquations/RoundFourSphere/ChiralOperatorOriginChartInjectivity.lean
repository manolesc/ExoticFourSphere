import MonopoleEquations.RoundFourSphere.ChiralOperatorEllipticity
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralOperator

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  unfold roundConformalFactor
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

theorem flat_isSmoothOn_univ : Frame.flat.IsSmoothOn univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {T : InversionChartPair X} {r s : ℕ} {v : TwoChartConnection r s}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}

theorem eq_zero_of_eq_zero_on_originChart [hS : Fact ClutchedBundleFlatCorrespondence] [hX : Fact ExistsCoordinateScale] [hC : Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) (hv : v.IsSmoothAntiSelfDual)
    (S : RoundClutchedBundle v P T) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {κ : TransitionCocycle T.toFiniteAtlas W} (hκ : κ.IsOrthogonalCocycle) (z : κ.smoothSections) (hz : ∀ y, z.1 T.originChartIndex y = 0) : z = 0 := by
  obtain ⟨σ, -, hl⟩ := (hX.out X T.toFiniteAtlas W κ hκ).1 S.metric.frameGeometry
  have hd := (hS.out r s V P 0 hP X T v hv).2.2.2 S
  have hint := (hd.2.2.2.2.2.1 (fun a x => ⟪z.1 a x, z.1 a x⟫)
    ((hC.out S.metric.frameGeometry κ κ).isSmooth_inner hκ z.2.1 z.2.1).1).2
  apply σ.eq_zero_of_inner_self_eq_zero
  rw [hl, hint]
  simp [hz]

theorem injective_of_eqOn_chiralOperator [hS : Fact ClutchedBundleFlatCorrespondence] [hW : Fact ChiralOperatorConformalCovariance] [hWC : Fact WeightedSectionCalculus] [hCG : Fact GaugeConformalChange]
    [hTE : Fact FieldEquationTransitionCovariance] [hTC : Fact TransitionGroupoidLaws] [Fact ExistsCoordinateScale] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]
    (hP : P.IsQuaternionicUnitary) (hv : v.IsSmoothAntiSelfDual) (S : RoundClutchedBundle v P T) (D : S.bundle.positiveActionCocycle.smoothSections →ₗ[ℝ] S.bundle.negativeActionCocycle.smoothSections)
    (hD : ∀ u, T.toFiniteAtlas.EqOnTargets (D u).1 fun a => P.chiralOperator (S.metric.frame a) (v.roundPotentials a) (u.1 a)) : LinearMap.ker D = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro χ hχ
  have hd := hS.out r s V P 0 hP X T v hv
  have hU := hd.2.2.1
  have hw := ((hd.2.2.2 S).2.2.1 χ.1).1 χ.2
  have h0 : ∀ y, P.chiralOperator Frame.stereographicSphere (fun y => roundConformalFactor y • v.potential y) (χ.1 T.originChartIndex) y = 0 := by
    intro y
    have := hD χ T.originChartIndex (x := y) (by simp [hU])
    have h1 : v.roundPotentials T.originChartIndex = fun y => roundConformalFactor y • v.potential y := rfl
    simp only [hχ, S.frame_eq_stereographicSphere, h1, Submodule.coe_zero, Pi.zero_apply] at this
    exact this.symm
  have hWv := hW.out r s V P 0 hP v hv
  set ρ : RealFourSpace → V →L[ℝ] V := fun y => P.positiveAction (clutchingTransition v.clutchingMap y) with hρ
  set ρ' : RealFourSpace → V →L[ℝ] V := fun y => P.positiveAction (star (clutchingTransition v.clutchingMap y)) with hρ'
  have hk' : ContDiffOn ℝ ∞ (fun y => star (clutchingTransition v.clutchingMap y)) {0}ᶜ := by
    have : StarModule ℝ ℍ := ⟨fun c q => by ext <;> simp⟩
    exact (starL' ℝ : SpinGaugeMonoid r s ≃L[ℝ] SpinGaugeMonoid r s).contDiff.comp_contDiffOn hWv.1.1
  have hsm : ContDiffOn ℝ ∞ ρ' {0}ᶜ := by
    refine ContDiffOn.mul (P.quaternionMul.contDiff.comp_contDiffOn hk'.fst) ?_
    exact hP.contDiff_groupAction.comp_contDiffOn hk'.snd.snd
  have hinv : ∀ y, y ≠ 0 → (∀ w, ‖ρ y w‖ = ‖w‖) ∧ ∀ w, ρ y (ρ' y w) = w := by
    intro y hy
    have hk := hWv.1.2 y hy
    refine ⟨(hTE.out.norm_action_of_mem_unitary hP hk).1, fun w => ?_⟩
    rw [hρ, hρ']
    simp only
    rw [← ContinuousLinearMap.mul_apply, ← ((hTC.out.action_mul hP).2.2 _ _).1,
      Unitary.mul_star_self_of_mem hk, (hTC.out.action_mul hP).1]
    rfl
  have hW3 := (hWC.out V ρ ρ' 3 hsm hinv).2.1 _ _ hw
  have hΦ := hWv.2.2.2.2.1 _ ⟨_, hW3⟩ fun y => ?_
  · have hB := liftedPrincipalBundle_adjointCocycle_operations S.bundle hP
    refine eq_zero_of_eq_zero_on_originChart hP hv S hB.positiveActionCocycle_isOrthogonalCocycle χ fun y => ?_
    have := congrFun hΦ y
    simp only [Pi.zero_apply, smul_eq_zero] at this
    exact this.resolve_left (Real.rpow_pos_of_pos (roundConformalFactor_pos y) _).ne'
  · have hc := (hCG.out.chiralOperator_conformalRescale (P := P) (A := v.potential) hP flat_isSmoothOn_univ contDiff_roundConformalFactor.contDiffOn
      (fun x _ => roundConformalFactor_pos x) y (mem_univ y)
      ((hW3.contDiff.differentiable (by simp)) y)).1
    have he : (fun y => roundConformalFactor y ^ (3 / 2 : ℝ) • (roundConformalFactor y ^ (-((3 : ℕ) / 2) : ℝ) • χ.1 T.originChartIndex y)) = χ.1 T.originChartIndex := by
      funext y
      rw [smul_smul, ← Real.rpow_add (roundConformalFactor_pos y)]
      norm_num
    rw [he] at hc
    have := hc.symm.trans (h0 y)
    exact (smul_eq_zero.1 this).resolve_left (Real.rpow_pos_of_pos (roundConformalFactor_pos y) _).ne'

end ChiralOperator
end MonopoleEquations
