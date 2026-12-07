import MonopoleEquations.ThinTubeGluing.CutoffDivergenceInequality
import MonopoleEquations.SectionSpacesAndFibreAlgebras.BundleCocyclesOrthogonal
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalizedCurrentCoercivity
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (h : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by beta_reduce; rw [h.1 a b x hx], fun a => continuousOn_const.mul (h.2 a)⟩

theorem isContinuous_sub {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x - g a x :=
  ⟨fun a b x hx => by beta_reduce; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).sub (hg.2 a)⟩
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isSection_localize_sq_smul_matterCurrent (S : ConformalStructureData B) (O : Set X) (c₀ : Configuration 𝒜 2 2 RepresentationSpace) (v : 𝒜.LocalFamily FieldSpace)
    (hS : S.IsLocallySeedEquivalent O c₀) (hv : B.configCocycle.IsSmoothSectionOn O v) (χ : X → ℝ) (hχO : tsupport χ ⊆ O) :
    ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor S.metric.frameGeometry).IsSection
      fun a y => 𝒜.localize χ a y • (𝒜.localize χ a y • matterCurrent (c₀.toFields a y).snd (v a y)) := by
  intro a b x hx
  show 𝒜.localize χ a x • (𝒜.localize χ a x • matterCurrent (c₀.toFields a x).snd (v a x)) =
    pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 (𝒜.localize χ b (𝒜.transition a b x) • (𝒜.localize χ b (𝒜.transition a b x) •
      matterCurrent (c₀.toFields b (𝒜.transition a b x)).snd (v b (𝒜.transition a b x))))
  rw [localize_transition χ a b x hx, map_smul, map_smul]
  by_cases h : 𝒜.localize χ a x = 0
  · simp [h]
  · have hxO := mem_chartTargetOver_of_localize_ne_zero χ O hχO a x hx.1 h
    have e1 : (c₀.toFields a x).snd = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) (c₀.toFields b (𝒜.transition a b x)).snd :=
      (hS.isConfigurationOver.eq_transition_on_overlap a b x ⟨hx, hxO⟩).2
    have e2 : v a x = fieldSymmetryAction (B.liftedTransition a b x) (v b (𝒜.transition a b x)) := hv.2 a b x ⟨hx, hxO⟩
    rw [e1, e2]
    congr 2
    exact matterCurrent_fieldSymmetryAction (B.liftedTransition a b x) (B.liftedTransition_mem_unitary a b x hx) ((S.metric.isTransition a b).isLocalIsometry.norm_frameChange_apply x hx) _ _

theorem isContinuous_localize_sq_mul_normSq (O : Set X) (hO : IsOpen O) (v : 𝒜.LocalFamily FieldSpace) (hv : B.configCocycle.IsSmoothSectionOn O v) (χ : X → ℝ)
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ) (hχO : tsupport χ ⊆ O) :
    𝒜.IsContinuous fun a x => 𝒜.localize (fun p => χ p ^ 2) a x * ‖v a x‖ ^ 2 := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  refine ⟨fun a b x hx => ?_, fun a => ?_⟩
  · show 𝒜.localize χ a x ^ 2 * ‖v a x‖ ^ 2 = 𝒜.localize χ b (𝒜.transition a b x) ^ 2 * ‖v b (𝒜.transition a b x)‖ ^ 2
    rw [localize_transition χ a b x hx]
    by_cases h : 𝒜.localize χ a x = 0
    · simp [h]
    · have hxO := mem_chartTargetOver_of_localize_ne_zero χ O hχO a x hx.1 h
      rw [hv.2 a b x ⟨hx, hxO⟩,
        ((Fact.out (p := BundleCocyclesOrthogonal)) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isValid B).1.norm_apply_eq a b x hx]
  · exact continuousOn_smul_of_eq_zero_on_open (hA.isOpen_chartImage O hO a) (isOpen_chartDomainOffSupport χ a) (chartTarget_subset_union_chartDomainOffSupport χ O hχO a)
      (g := fun x => 𝒜.localize χ a x ^ 2) (h := fun x => ‖v a x‖ ^ 2)
      ((hA.isSmooth_localize hχ a).continuousOn.pow 2) (fun x hx => by simp [localize_eq_zero_of_mem_chartDomainOffSupport χ a x hx])
      ((hv.1 a).continuousOn.norm.pow 2)

end
end LocalizedCurrentCoercivity
end MonopoleEquations
