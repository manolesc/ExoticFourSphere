import MonopoleEquations.LinearizationLimits.PointwiseAdjoint
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SpanningProjection

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def admissibleWordValues (M : CompatibleMetric B) (m : ℝ) (c : Configuration 𝒜 r s V) : Set B.positiveFieldCocycle.smoothSections :=
  {u | ∃ w : OperatorWord 𝒜 r s V, w.IsAdmissible B ∧ u.1 = M.wordValue m c w}

variable (M : CompatibleMetric B) (m : ℝ) (c : Configuration 𝒜 r s V) (σ : InnerProductScale B.positiveFieldCocycle.smoothSections) (T Q : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections)

theorem projection_apply_eq_of_mem_admissibleWordValues (hS : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∀ u : B.positiveFieldCocycle.smoothSections,
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = w.sourceTerm P (M.wordValue m c) a x) → Q u = u)
    (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) (K : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections)
    (hK : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = o.apply P a x (u.1 a x)) :
    ∀ u ∈ admissibleWordValues M m c, Q (K u) = K u := by
  rintro u ⟨w, hw, hu⟩
  refine hS (.applyMap o w) ⟨ho, hw⟩ (K u) fun a x hx => ?_
  rw [hK u a x hx, hu]; rfl

theorem exists_bundleMap_commute_projection (hP : P.IsQuaternionicUnitary) (hD : BundleMapOrderZeroWithAdjoint) (hCA : HasSmoothSectionCalculus) (hOp : SourcesAreSmoothSections) (hκ : B.positiveFieldCocycle.IsOrthogonalCocycle)
    (hc : IsEquivalentToCoordinateNorm σ) (hl : ZerothInnerEqIntegral M.frameGeometry σ) (hQ : σ.IsOrthogonalProjection (admissibleWordValues M m c) T Q)
    (hS : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∀ u : B.positiveFieldCocycle.smoothSections,
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = w.sourceTerm P (M.wordValue m c) a x) → Q u = u)
    (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) :
    ∃ K : B.positiveFieldCocycle.smoothSections →ₗ[ℝ] B.positiveFieldCocycle.smoothSections, (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = o.apply P a x (u.1 a x)) ∧
      ∀ u, Q (K u) = K (Q u) := by
  obtain ⟨hop, -⟩ := hOp r s V X P 𝒜 B M hP
  obtain ⟨-, hoS, ⟨L, C, hL, hLapp, -⟩, -⟩ := hop o ho
  obtain ⟨K, Ks, h1, h2, hb, hb', hadj⟩ := exists_orderZero_operator_with_adjoint hD M.frameGeometry hκ σ hc hl L hL (fun u hu => by
    have e : (fun a x => L a x (u a x)) = fun a x => o.apply P a x (u a x) := by
      funext a x; exact hLapp a x _
    rw [e]; exact hoS u hu)
  have hK : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = o.apply P a x (u.1 a x) := fun u a x hx => by
    rw [h1 u a x hx, hLapp]
  have hKs : ∀ v a, ∀ x ∈ 𝒜.chartTarget a, (Ks v).1 a x = (pointwiseAdjoint o).apply P a x (v.1 a x) := fun v a x hx =>
    ext_inner_right ℝ fun w => by rw [h2 v a x hx, hLapp, inner_apply_right_eq_pointwiseAdjoint hP o ho]
  exact ⟨K, hK, hQ.comm_of_adjoint_preserves K Ks hb hb' hadj fun u hu => ⟨projection_apply_eq_of_mem_admissibleWordValues M m c Q hS o ho K hK u hu,
    projection_apply_eq_of_mem_admissibleWordValues M m c Q hS (pointwiseAdjoint o) (pointwiseAdjoint_isAdmissible hCA M.frameGeometry o ho) Ks hKs u hu⟩⟩

theorem projection_bilinear_eq_self_of_fixed (hD : BundleMapOrderZeroWithAdjoint) (hκ : B.positiveFieldCocycle.IsOrthogonalCocycle) (hc : IsEquivalentToCoordinateNorm σ) (hl : ZerothInnerEqIntegral M.frameGeometry σ)
    (hQ : σ.IsOrthogonalProjection (admissibleWordValues M m c) T Q)
    (hval : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → M.wordValue m c w ∈ B.positiveFieldCocycle.smoothSections)
    (Bil : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
    (hbs : ∀ u v, B.positiveFieldCocycle.IsSmoothSection u → B.positiveFieldCocycle.IsSmoothSection v → B.positiveFieldCocycle.IsSmoothSection fun a x => Bil (u a x) (v a x))
    (hw : ∀ w w' : OperatorWord 𝒜 r s V, w.IsAdmissible B → w'.IsAdmissible B → ∀ u : B.positiveFieldCocycle.smoothSections,
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = Bil (M.wordValue m c w a x) (M.wordValue m c w' a x)) → Q u = u)
    (y y' : B.positiveFieldCocycle.smoothSections) (hy : Q y = y) (hy' : Q y' = y') (u : B.positiveFieldCocycle.smoothSections)
    (hu : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = Bil (y.1 a x) (y'.1 a x)) : Q u = u := by
  have step1 : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∀ u : B.positiveFieldCocycle.smoothSections,
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = Bil (M.wordValue m c w a x) (y'.1 a x)) → Q u = u := by
    intro w hwo u hu
    have hv := hval w hwo
    obtain ⟨K, -, h1, -, hb, -, -⟩ := exists_orderZero_operator_with_adjoint hD M.frameGeometry hκ σ hc hl (fun a x => Bil (M.wordValue m c w a x))
      (fun a => Bil.contDiff.comp_contDiffOn (hv.1.1 a)) (fun u hu => hbs _ _ hv.1 hu)
    have hKA : ∀ z ∈ admissibleWordValues M m c, Q (K z) = K z := by
      rintro z ⟨w', hw', hz⟩
      exact hw w w' hwo hw' (K z) fun a x hx => by rw [h1 z a x hx, hz]
    have e : u = K y' := smoothSections_ext fun a x hx => by rw [hu a x hx, h1 y' a x hx]
    rw [e]; exact hQ.bounded_preserves_range K hb hKA y' hy'
  obtain ⟨K, -, h1, -, hb, -, -⟩ := exists_orderZero_operator_with_adjoint hD M.frameGeometry hκ σ hc hl (fun a x => Bil.flip (y'.1 a x))
    (fun a => Bil.flip.contDiff.comp_contDiffOn (y'.2.1.1 a)) (fun v hv => by
      simpa only [ContinuousLinearMap.flip_apply] using hbs _ _ hv y'.2.1)
  have hKA : ∀ z ∈ admissibleWordValues M m c, Q (K z) = K z := by
    rintro z ⟨w, hwo, hz⟩
    exact step1 w hwo (K z) fun a x hx => by rw [h1 z a x hx, hz, ContinuousLinearMap.flip_apply]
  have e : u = K y := smoothSections_ext fun a x hx => by
    rw [hu a x hx, h1 y a x hx, ContinuousLinearMap.flip_apply]
  rw [e]; exact hQ.bounded_preserves_range K hb hKA y hy

end
end SpanningProjection
end MonopoleEquations
