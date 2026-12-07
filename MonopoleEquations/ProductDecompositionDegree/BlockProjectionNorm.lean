import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlockProjectionNorm
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem integral_congr_of_eqOnTargets [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) {f g : 𝒜.LocalFamily ℝ} (h : 𝒜.EqOnTargets f g) : G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral
  congr 1
  funext p
  unfold FiniteAtlas.globalize
  exact h _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def sndProjectionCLM (π : V →L[ℝ] V) : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V := orthogonalSumProd 0 (π ∘L orthogonalSumSnd _ _)

theorem sndProjectionCLM_apply (π : V →L[ℝ] V) (w : ConfigurationFibre r s V) : (sndProjectionCLM (r := r) (s := s) π w) = WithLp.toLp 2 (0, π w.snd) := by
  simp [sndProjectionCLM, orthogonalSumProd, orthogonalSumSnd]

theorem eq_of_eq_on_image_of_range_eq_closure {H Γ A Z : Type} [TopologicalSpace H] [TopologicalSpace Z] [T2Space Z]
    (ι : A → H) (G : Set A) (val : Γ → H) (hr : range val = closure (ι '' G))
    (φ ψ : H → Z) (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ w ∈ G, φ (ι w) = ψ (ι w)) (γ : Γ) :
    φ (val γ) = ψ (val γ) := by
  have hm : val γ ∈ closure (ι '' G) := hr ▸ mem_range_self γ
  have hs : ι '' G ⊆ {x | φ x = ψ x} := by
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  exact closure_minimal hs (isClosed_eq hφ hψ) hm

theorem inner_sndProjectionCLM_self (π : V →L[ℝ] V) (w : ConfigurationFibre r s V) :
    ⟪sndProjectionCLM (r := r) (s := s) π w, sndProjectionCLM (r := r) (s := s) π w⟫ = ‖π w.snd‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, sndProjectionCLM_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp

theorem norm_groupAction_of_mem_unitary {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    ‖P.groupAction g v‖ = ‖v‖ := by
  have h : ‖P.groupAction g v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply,
      ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg, hP.groupAction_one, ContinuousLinearMap.one_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem norm_apply_groupAction_of_isEquivariantProjection {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {π : V →L[ℝ] V} (hb : P.IsEquivariantProjection π) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) : ‖π (P.groupAction g v)‖ = ‖π v‖ := by
  rw [← ContinuousLinearMap.mul_apply, hb.2.2.2 g, ContinuousLinearMap.mul_apply, norm_groupAction_of_mem_unitary hP hg]

theorem isConstantBundleMap_sndProjectionCLM {P : QuaternionicRepresentation r s V} {π : V →L[ℝ] V} (hb : P.IsEquivariantProjection π) (B : LiftedPrincipalBundle P 𝒜) :
    B.configCocycle.IsConstantBundleMap B.configCocycle (sndProjectionCLM π) := by
  intro a b x hx
  have hc : ∀ v, B.positiveActionCocycle a b x (π v) = π (B.positiveActionCocycle a b x v) := by
    intro v
    have h1 := ContinuousLinearMap.ext_iff.1 (hb.2.2.2 (B.liftedTransition a b x).2.2) v
    have h2 := ContinuousLinearMap.ext_iff.1 (hb.2.2.1 (B.liftedTransition a b x).1) (P.groupAction (B.liftedTransition a b x).2.2 v)
    simp only [ContinuousLinearMap.mul_apply] at h1 h2
    simp only [LiftedPrincipalBundle.positiveActionCocycle, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply]
    rw [← h1, h2]
  ext w
  simp [sndProjectionCLM_apply, LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, hc]

theorem exists_isGauge_snd_act_eq_groupAction [Fact FibreAlgebraOperationsContinuousLinear] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}
    (hg : 𝒟.IsGeometric 𝒮) (t : ℝ) {g : B.fibreAlgebraCocycle.smoothSections} (hgG : g ∈ 𝒮.gaugeGroup) :
    ∃ h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s), B.IsGaugeTransformation h ∧ ∀ (u : B.configCocycle.smoothSections) a, ∀ x ∈ 𝒜.chartTarget a,
      ((𝒮.gaugeAction t g u).1 a x).snd = P.groupAction (h a x) ((u.1 a x).snd) := by
  obtain ⟨h, hh, hw⟩ := (hg.mem_gaugeGroup_iff g).1 hgG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, -, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  refine ⟨h, hh, fun u a x hx => ?_⟩
  show ((𝒮.configRep g u + 𝒮.derivCoupling (𝒮.covDeriv t g) g).1 a x).snd = _
  rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, hg.configRep_apply g u a x hx, hg.derivCoupling_apply _ g a x hx, hw a x hx,
    WithLp.add_snd]
  simp [FibreAlgebra.actOnConfig, FibreAlgebra.negDerivMulStar, QuaternionicRepresentation.gaugeToFibreAlgebra, (hmk _ _ _ _).2.2.1]

end BlockProjectionNorm
end MonopoleEquations
