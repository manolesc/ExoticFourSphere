import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationAdjointSurjectivity

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem fst_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W W') : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (orthogonalSumFst W W') f s
theorem snd_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W W') : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (orthogonalSumSnd W W') f s
theorem orthogonalSum_ext {p q : OrthogonalSum W W'} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)
@[simp] theorem orthogonalSumMk_fst (u : W) (v : W') : (orthogonalSumMk u v).fst = u := by simp [orthogonalSumMk]
@[simp] theorem orthogonalSumMk_snd (u : W) (v : W') : (orthogonalSumMk u v).snd = v := by simp [orthogonalSumMk]
theorem orthogonalSumMk_zero : (orthogonalSumMk (0 : W) (0 : W')) = 0 := by simp [orthogonalSumMk]
theorem inner_orthogonalSum (p q : OrthogonalSum W W') : ⟪p, q⟫ = ⟪p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫ := by
  simp [WithLp.prod_inner_apply]
theorem orthogonalSumMk_sum_smul {ι : Type} (s : Finset ι) (a b : ι → ℝ) (v : ι → OrthogonalSum W W') :
    orthogonalSumMk (∑ i ∈ s, a i • v i).fst (∑ i ∈ s, b i • v i).snd =
      ∑ i ∈ s, a i • orthogonalSumMk (v i).fst (0 : W') + ∑ i ∈ s, b i • orthogonalSumMk (0 : W) (v i).snd := by
  apply orthogonalSum_ext
  · simp [fst_sum]
  · simp [snd_sum]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem exists_deformationLinearMaps_of_isConnection [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact SubmoduleGeEllipticRangeEqTop] [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary)
    (A : Fin 𝒜.numCharts → GaugePotential r s) (hA : M.IsConnection A) :
    ∃ (Dp : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.negativeFieldCocycle.smoothSections) (Dm : B.negativeFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections) (σ : InnerProductScale B.positiveFieldCocycle.smoothSections),
      (∀ u, 𝒜.EqOnTargets (Dp u).1 (M.localDeformationOperator A u.1)) ∧ (∀ u, 𝒜.EqOnTargets (Dm u).1 (M.localDeformationAdjoint A u.1)) ∧ ZerothInnerEqIntegral M.frameGeometry σ ∧
      (∀ y, (∀ χ, σ.innerForm 0 y (Dm χ) = 0) → Dp y = 0) ∧
      ∀ E : Submodule ℝ B.positiveFieldCocycle.smoothSections, LinearMap.range Dm ≤ E →
        (∀ y, (∀ e ∈ E, σ.innerForm 0 y e = 0) → y = 0) → E = ⊤ := by
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  obtain ⟨Dp, Dm, T, hops, -, -, hG⟩ := (Fact.out : ExistsResolventOnSections) r s V X P 𝒜 B M hP 1 A one_pos hA
  obtain ⟨σ, hσc, hσl⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hD.1).1 M.frameGeometry
  obtain ⟨σ', hσc', hσl'⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 (DeformationTargetFiber r s V) B.negativeFieldCocycle hD.2.1).1 M.frameGeometry
  obtain ⟨hg, hg', hell, -⟩ := hG σ σ' hσc hσc' hσl hσl'
  refine ⟨Dp, Dm, σ, hops.deformation_eqOn, hops.adjoint_eqOn, hσl, ?_, ?_⟩
  · intro y hy
    have h := hell.overdetermined_elliptic.inner_apply_eq_inner_adjoint y (Dp y)
    rw [hy (Dp y)] at h
    exact σ'.eq_zero_of_inner_self_eq_zero _ h
  · intro E hE hy
    exact ((Fact.out : SubmoduleGeEllipticRangeEqTop) _ σ' _ σ Dm Dp hg' hg ⟨hell.adjoint_overdetermined_elliptic, hell.overdetermined_elliptic⟩ E hE).1 hy

theorem isSmoothSection_zero [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) : κ.IsSmoothSection fun _ _ => (0 : W) :=
  ((@Fact.out HasSmoothSectionCalculus _) G κ κ).isSmoothSection_zero

theorem orthogonalSumMk_mem_smoothSections [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {f : 𝒜.LocalFamily V} {g : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)}
    {h : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))} (hf : B.positiveActionCocycle.IsSmoothSection f) (hg : B.adjointCocycle.IsSmoothSection g) (hh : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection h)
    (hj : ∀ a x, x ∉ 𝒜.chartTarget a → f a x = 0 ∧ g a x = 0 ∧ h a x = 0) :
    (fun a x => orthogonalSumMk (f a x) (orthogonalSumMk (g a x) (h a x))) ∈ B.positiveFieldCocycle.smoothSections := by
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  refine ⟨(hD.2.2.2.2.1 _).2 ⟨by simpa using hf, by simpa using hg, by simpa using hh⟩, fun a x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hj a x hx
  simp [h1, h2, h3, orthogonalSumMk_zero]

theorem isSmoothSection_components_of_mem_smoothSections [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : u ∈ B.positiveFieldCocycle.smoothSections) :
    B.positiveActionCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧ B.adjointCocycle.IsSmoothSection (fun a x => (u a x).snd.fst) ∧
      (B.selfDualCocycle B.adjointCocycle).IsSmoothSection (fun a x => (u a x).snd.snd) :=
  ((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.2.2.2.1 u |>.1 hu.1

end DeformationAdjointSurjectivity
end MonopoleEquations
