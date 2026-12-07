import MonopoleEquations.LinearizationLimits.DeformationBlockInclusions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationBlockInclusions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem exists_isSmoothSection_eq_at [Fact FunctionLinearEndomorphismIsBundleMap] [Fact HasAssociatedBundleCocycles] (B : LiftedPrincipalBundle P 𝒜) (hP : P.IsQuaternionicUnitary) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) (w : SelfDualTensor ℝ) : ∃ ϖ, (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection ϖ ∧ ϖ a x = w := by
  obtain ⟨hB⟩ := (inferInstance : Fact HasAssociatedBundleCocycles)
  have hv : (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle := (hB (B := B) (TransitionCocycle.trivial 𝒜 ℝ) hP).selfDualCocycle_isOrthogonalCocycle (trivial_isOrthogonalCocycle 𝒜)
  have hT := Fact.out (p := FunctionLinearEndomorphismIsBundleMap)
  obtain ⟨u, hu, hev⟩ := ((hT X 𝒜 (SelfDualTensor ℝ) _ hv).1 a x hx).1 w
  exact ⟨u, hu.1, hev.self_of_nhds⟩

theorem isEquivariantProjection_mul_positiveAction_comm {p : V →L[ℝ] V} (h : P.IsEquivariantProjection p) (k : SpinGaugeMonoid r s) : p * P.positiveAction k = P.positiveAction k * p := by
  simp only [QuaternionicRepresentation.positiveAction]
  rw [← mul_assoc, h.2.2.1, mul_assoc, h.2.2.2, mul_assoc]

theorem mem_chartTarget_of_mem_overlap (a b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a ∧ 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  ⟨hx.1, (𝒜.chart b).map_source hx.2⟩

theorem orthogonalSumMk_projection_mem_smoothSections {B : LiftedPrincipalBundle P 𝒜} {p : V →L[ℝ] V} (h : P.IsEquivariantProjection p) {Φ : 𝒜.LocalFamily V} (hΦ : Φ ∈ B.positiveActionCocycle.smoothSections) :
    (fun a x => (orthogonalSumMk (p (Φ a x)) (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) : DeformationDomainFiber r s V)) ∈ B.positiveFieldCocycle.smoothSections := by
  refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · have := ((spinorInclusion : V →L[ℝ] DeformationDomainFiber r s V) ∘L p).contDiff.comp_contDiffOn (hΦ.1.1 a)
    simpa [Function.comp_def] using this
  · show orthogonalSumMk (p (Φ a x)) 0 = B.positiveFieldCocycle a b x (orthogonalSumMk (p (Φ b (𝒜.transition a b x))) 0)
    rw [positiveFieldCocycle_orthogonalSumMk_zero, hΦ.1.2 a b x hx]
    have := congrArg (fun T : V →L[ℝ] V => T (Φ b (𝒜.transition a b x))) (isEquivariantProjection_mul_positiveAction_comm h (B.liftedTransition a b x))
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at this
    exact congrArg (fun v => (orthogonalSumMk v 0 : DeformationDomainFiber r s V)) this
  · show orthogonalSumMk (p (Φ a x)) 0 = 0
    rw [hΦ.2 a x hx, map_zero]; rfl

end DeformationBlockInclusions

open DeformationBlockInclusions in
theorem wordSpanProjectorFixesAdjoint_of_tensorial [Fact FunctionLinearEndomorphismIsBundleMap] [Fact HasAssociatedBundleCocycles] : WordSpanProjectorFixesAdjoint := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP m c π n β hc hβ hG hπ
  have hfc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ (c' : GaugeFactor r s → ℝ) u, π a x (orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale c' u.snd.fst) 0)) =
      orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale c' (π a x u).snd.fst) 0) :=
    fun a x hx c' u => hπ.comm_op_apply (.couplingScale c') trivial a x hx u
  have hf1 := fun a x (hx : x ∈ 𝒜.chartTarget a) => hfc a x hx 1
  have hi0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ ξ, π a x (scalarInclusion ξ) = scalarInclusion (scalarBlock (π a x) ξ) :=
    fun a x hx => apply_scalarInclusion_eq_scalarInclusion_scalarBlock (hf1 a x hx)
  have hNR := hG.isIrreducible (fun a x => scalarBlock (π a x)) ?coc ?par ?proj
  case coc =>
    intro a b x hx
    obtain ⟨hxa, hyb⟩ := mem_chartTarget_of_mem_overlap a b hx
    ext1 ξ
    have h := congrArg (fun T => T (scalarInclusion ξ)) (hπ.cocycle_comm a b x hx)
    simp only [ContinuousLinearMap.comp_apply] at h
    show scalarProjection (π a x (scalarInclusion (B.adjointCocycle a b x ξ))) = B.adjointCocycle a b x (scalarProjection (π b (𝒜.transition a b x) (scalarInclusion ξ)))
    rw [← positiveFieldCocycle_scalarInclusion, h, hi0 b _ hyb, positiveFieldCocycle_scalarInclusion]
    simp
  case par =>
    intro a
    exact parallel_conj_of_intertwining (𝒜.chart a).open_target scalarProjection scalarInclusion (fun x _ i w => scalarProjection_domainFiberConnection P _ _ x i w)
      (fun x _ i w => domainFiberConnection_scalarInclusion P _ _ x i w) (hπ.isParallel a)
  case proj =>
    intro a x hx
    exact ⟨scalarBlock_mul_self_of_mul_self (hπ.mul_self_and_symmetric a x hx).1 (hf1 a x hx), inner_scalarBlock_comm_of_symmetric (hπ.mul_self_and_symmetric a x hx).2 (hf1 a x hx),
      scalarBlock_mul_couplingScale_comm (hfc a x hx)⟩
  have hid : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ ξ, scalarBlock (π a x) ξ = ξ := by
    intro a x hx
    apply apply_eq_self_of_forall_basis_eq
    rintro (⟨f, k⟩ | b)
    · rcases hNR f with hz | ho
      · exfalso
        obtain ⟨j, a', x', hx', i, k', hne⟩ := hG.exists_moment_ne_zero f
        have hy := orthogonalSumMk_projection_mem_smoothSections (hβ.isEquivariantProjection j) hc.2
        have hfixy : ∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x (orthogonalSumMk (β j (c.matterField a x)) 0) = orthogonalSumMk (β j (c.matterField a x)) 0 :=
          fun a x hx => (hπ.apply_wordValue (.applyMap (.blockProjection (β j)) .field) ⟨hβ.isEquivariantProjection j, trivial⟩ a x hx).2
        have hmu := hπ.apply_scaledMomentMap _ hy _ hy (fun a x hx => ⟨hfixy a x hx, hfixy a x hx⟩) a' x' hx'
        simp only [orthogonalSumMk_fst] at hmu
        set v := β j (c.matterField a' x')
        obtain ⟨ϖ, hϖ, hϖx⟩ := exists_isSmoothSection_eq_at B hP a' x' hx' (EuclideanSpace.single i (1 : ℝ))
        have hcm := hπ.comm_op_apply (.selfDualToScalar ϖ) hϖ a' x' hx' (orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 v v)))
        simp only [LinearBundleMap.apply, orthogonalSumMk_snd] at hcm
        rw [hmu] at hcm
        simp only [orthogonalSumMk_snd, hϖx, sum_single_smul_eq] at hcm
        have hT : (P.scaledMomentMap 1 v v) i = P.momentMap v i := by
          simp [QuaternionicRepresentation.scaledMomentMap, QuaternionicRepresentation.momentMap, couplingScale_one]
        rw [hT] at hcm
        have h0 : scalarBlock (π a' x') (P.momentMap v i) = P.momentMap v i := by
          rw [scalarBlock_apply, hcm]; rfl
        apply hne
        have e1 : P.momentMap v i (.inl (f, k')) = ⟪InfinitesimalGaugeAlgebra.basisVector (.inl (f, k')), P.momentMap v i⟫ := by
          simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.inner_single_left]
        rw [e1, ← h0, ← inner_scalarBlock_comm_of_symmetric (hπ.mul_self_and_symmetric a' x' hx').2 (hf1 a' x' hx'), hz a' x' hx' k', inner_zero_left]
      · exact ho a x hx k
    · have h := (hπ.apply_wordValue (.constant b) trivial a x hx).2
      change π a x (scalarInclusion (InfinitesimalGaugeAlgebra.basisVector (.inr b))) = scalarInclusion (InfinitesimalGaugeAlgebra.basisVector (.inr b)) at h
      rw [hi0 a x hx] at h
      simpa using congrArg scalarProjection h
  intro a x hx
  refine ⟨apply_orthogonalSumMk_fst_zero_of_sum_eq_one hβ.sum_eq_one (fun j u => hπ.comm_op_apply (.blockProjection (β j)) (hβ.isEquivariantProjection j) a x hx u), fun w => ?_⟩
  have hw : (orthogonalSumMk (0 : V) w : DeformationDomainFiber r s V) = scalarInclusion w.fst + selfDualSummandInclusion w.snd := by
    rw [scalarInclusion_apply, selfDualInclusion_apply, orthogonalSumMk_add_orthogonalSumMk, orthogonalSumMk_add_orthogonalSumMk, add_zero, add_zero, zero_add, orthogonalSumMk_fst_snd]
  have hP0 : ∀ η, π a x (selfDualSummandInclusion η) = selfDualSummandInclusion η := by
    intro η
    rw [selfDualTensor_eq_sum_single_smul η, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨ϖ, hϖ, hϖx⟩ := exists_isSmoothSection_eq_at B hP a x hx (EuclideanSpace.single k (1 : ℝ))
    have hcm := hπ.comm_op_apply (.scalarToSelfDual ϖ) hϖ a x hx (orthogonalSumMk 0 (orthogonalSumMk (η k) 0))
    simp only [LinearBundleMap.apply, orthogonalSumMk_snd, orthogonalSumMk_fst] at hcm
    have e2 : (π a x (orthogonalSumMk 0 (orthogonalSumMk (η k) 0))).snd.fst = η k := by
      rw [← scalarBlock_apply]; exact hid a x hx _
    rw [e2, hϖx] at hcm
    simpa using hcm
  rw [hw, map_add, hi0 a x hx, hid a x hx, hP0]

instance instFactWordSpanProjectorFixesAdjoint [Fact FunctionLinearEndomorphismIsBundleMap] [Fact HasAssociatedBundleCocycles] : Fact WordSpanProjectorFixesAdjoint :=
  ⟨wordSpanProjectorFixesAdjoint_of_tensorial⟩
end MonopoleEquations
