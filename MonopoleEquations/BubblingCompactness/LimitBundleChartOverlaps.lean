import MonopoleEquations.BubblingCompactness.LimitTransitionSmoothness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitConfigurationConvergence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {ι : Type}
  {l : Ultrafilter ι} {M' : CompatibleMetric B} {Bn : ι → LiftedPrincipalBundle P 𝒜} {M : ∀ n, CompatibleMetric (Bn n)}
  {c : ι → Configuration 𝒜 r s V} {S : Set X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {c' : Configuration 𝒜 r s V}

section
variable [Fact AtlasPropertiesHold]

theorem isAdmissible (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜

theorem isOpen_chartTargetOver_compl (hS : S.Finite) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTargetOver Sᶜ a) :=
  (isAdmissible 𝒜).isOpen_chartImage _ hS.isClosed.isOpen_compl a

theorem chartTargetOver_finite (hS : S.Finite) (a : Fin 𝒜.numCharts) : (𝒜.chartTargetOver S a).Finite :=
  (hS.image (𝒜.chart a)).subset fun x hx => ⟨(𝒜.chart a).symm x, hx.2, (𝒜.chart a).right_inv hx.1⟩

theorem transition_mem_chartTargetOver_compl {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (hxS : x ∈ 𝒜.chartTargetOver Sᶜ a) :
    𝒜.transition a b x ∈ 𝒜.chartTargetOver Sᶜ b := by
  have hA := isAdmissible 𝒜
  refine ⟨hA.overlap_subset b a (hA.transition_mem_overlap a b x hx), ?_⟩
  have e : (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := (𝒜.chart b).left_inv hx.2
  show (𝒜.chart b).symm (𝒜.transition a b x) ∈ Sᶜ
  rw [e]; exact hxS.2

theorem overlap_diff_chartTargetOver (a b : Fin 𝒜.numCharts) : 𝒜.overlap a b \ 𝒜.chartTargetOver S a = 𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a := by
  have hA := isAdmissible 𝒜
  ext x; simp only [mem_diff, mem_inter_iff, FiniteAtlas.chartTargetOver, mem_preimage, mem_compl_iff]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, hA.overlap_subset a b h1, fun h3 => h2 ⟨hA.overlap_subset a b h1, h3⟩⟩
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, fun h => h3 h.2⟩

theorem isOpen_overlap_inter_chartTargetOver_compl (hS : S.Finite) (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) :=
  ((isAdmissible 𝒜).isOpen_overlap a b).inter (isOpen_chartTargetOver_compl hS a)

theorem exists_ball_subset_overlap_mapsTo_ball (hS : S.Finite) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a)
    {ρb : ℝ} (hρb : 0 < ρb) : ∃ ρ > 0, ball x ρ ⊆ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a ∧
      MapsTo (𝒜.transition a b) (ball x ρ) (ball (𝒜.transition a b x) ρb ∩ 𝒜.chartTarget b) := by
  have hA := isAdmissible 𝒜
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (isOpen_overlap_inter_chartTargetOver_compl hS a b) x hx
  have hc : ContinuousAt (𝒜.transition a b) x :=
    (hA.contDiffOn_transition a b).continuousOn.continuousAt ((hA.isOpen_overlap a b).mem_nhds hx.1)
  obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 hc ρb hρb
  refine ⟨min δ ε, lt_min hδ hε, (ball_subset_ball (min_le_right _ _)).trans hεU, fun y hy => ?_⟩
  have hy' : y ∈ 𝒜.overlap a b := (hεU (ball_subset_ball (min_le_right _ _) hy)).1
  exact ⟨mem_ball.2 (hδψ (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _))),
    hA.overlap_subset b a (hA.transition_mem_overlap a b y hy')⟩
end

section
variable {B₂ : LiftedPrincipalBundle P 𝒜} {M₂ : CompatibleMetric B₂} {c₂ : Configuration 𝒜 r s V} {a b : Fin 𝒜.numCharts} {x : RealFourSpace}

theorem frameChange_eq_of_hasSameSpinAndCocycleDefect (hsib : HasSameSpinAndCocycleDefect B B₂) (hx : x ∈ 𝒜.overlap a b) : SpinGaugeMonoid.frameChange (B₂.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := by
  obtain ⟨h1, h2⟩ := hsib.spin_eq a b x hx
  simp only [SpinGaugeMonoid.frameChange, h1, h2]

theorem potential_eq_gaugeTransform_pullbackPotential (hsib : HasSameSpinAndCocycleDefect B B₂) (hc : M₂.IsSmoothConfiguration c₂) (hx : x ∈ 𝒜.overlap a b) :
    c₂.potential a x = gaugeTransform (M₂.frame a) (SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b)) (pullbackPotential (c₂.potential b) (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b))) x := by
  rw [hc.isConnection.eq_transitionPotential a b x hx]
  simp only [transitionPotential, gaugeTransform, pullbackPotential, frameChange_eq_of_hasSameSpinAndCocycleDefect hsib hx]

theorem groupAction_matterField_eq_quaternionMul (hP : P.IsQuaternionicUnitary) (hsib : HasSameSpinAndCocycleDefect B B₂) (hc : M₂.IsSmoothConfiguration c₂) (hx : x ∈ 𝒜.overlap a b)
    (gb : GaugeAmbientAlgebra r s) : P.groupAction (gb * star (SpinGaugeMonoid.gaugePart (B₂.liftedTransition a b) x)) (c₂.matterField a x) =
      P.quaternionMul (B.liftedTransition a b x).1 (P.groupAction gb (c₂.matterField b (𝒜.transition a b x))) := by
  have hs := hc.isSmoothSection.2 a b x hx
  have hu : (B₂.liftedTransition a b x).2.2 ∈ unitary (GaugeAmbientAlgebra r s) := (mem_unitary_spinGaugeMonoid_iff.1 (B₂.liftedTransition_mem_unitary a b x hx)).2.2
  rw [hs]
  simp only [LiftedPrincipalBundle.positiveActionCocycle, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, SpinGaugeMonoid.gaugePart]
  rw [(hsib.spin_eq a b x hx).1]
  have hq := congrArg (fun L => L ((P.groupAction (B₂.liftedTransition a b x).2.2) (c₂.matterField b (𝒜.transition a b x))))
    (hP.groupAction_commute_quaternionMul (gb * star (B₂.liftedTransition a b x).2.2) (B.liftedTransition a b x).1)
  simp only [ContinuousLinearMap.mul_apply] at hq
  rw [hq, ← ContinuousLinearMap.mul_apply (P.groupAction _), ← hP.groupAction_mul, mul_assoc,
    Unitary.star_mul_self_of_mem hu, mul_one]
end

end LimitConfigurationConvergence
end MonopoleEquations
