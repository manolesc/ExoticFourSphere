import MonopoleEquations.RoundFourSphere.StereographicDeformationOperator
open scoped Topology ContDiff Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open AntiSelfDualZeroSet

theorem tangentSpaceCorrespondence_holds [Fact ClutchedBundleFlatCorrespondence] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact MetricConformalChange] [Fact GaugeConformalChange]
    [Fact CodiffSelfDualIdentities] [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact EllipticRegularityBootstrap] : LinearizationOnSmoothSections := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ
  have hV : Γ.scaledSystem.IsAdmissible :=
    (Fact.out : ScaledSystemValid) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle Γ.deformationPath Γ.scaledSystem Γ.isGeodesic
  have hR := Γ.completedRealization.isLevelCompletion
  have sd := ((Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 (zeroRepresentation_isQuaternionicUnitary r s) X T v hv).2.2.2 Γ.bundleData
  have gd := (Fact.out : GeometricSystemCorrespondence) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle Γ.deformationPath Γ.scaledSystem Γ.isGeodesic 0
  have he : ∀ a, (Γ.deformationPath.metric 0).frame a = Frame.stereographicSphere := fun a => by rw [Γ.metric_eq]; exact Γ.bundleData.frame_eq_stereographicSphere a
  have hA0 : ∀ a, (Γ.deformationPath.configuration 0 (0 : Γ.smoothConfigSections).1).potential a = v.roundPotentials a := fun a => by
    funext x; simp [DeformationPath.configuration, Γ.referencePotential_eq]
  have hU : ∀ y, y ∈ T.toFiniteAtlas.chartTarget T.originChartIndex := fun y => by rw [chartTarget_eq_univ]; trivial
  have hsm : ∀ (u : Γ.smoothConfigSections) a, ContDiff ℝ ∞ (u.1 a) := fun u a => by
    have := u.2.1.1 a; rw [chartTarget_eq_univ] at this; exact contDiffOn_univ.1 this
  refine ⟨fun a hDF hδ => ?_, fun u => (sd.2.2.2.2.1 _).1 (fst_mem_smoothSections Γ u), fun u h => ?_,
    fun ξ ξ1 hξ => ?_⟩
  · obtain ⟨u, hu, hDF0⟩ := exists_smooth_kernel_preimage_of_deriv_eq_zero hV hR a hDF hδ
    refine ⟨u, hu, fun y => ?_⟩
    have h1 := congrArg (fun z => z.fst.snd) ((gd.2.2.2.2.2.2 0 T.originChartIndex y (hU y)).2.1 u)
    simp only [zeroRepresentation_deformationOperator_fst_snd, hDF0, he, hA0] at h1
    have hf : (fun y => (u.1 T.originChartIndex y).fst) = fun y => roundConformalFactor y • ((roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst) := by
      funext y; rw [smul_smul, mul_inv_cancel₀ (roundConformalFactor_pos y).ne', one_smul]
    have hd : DifferentiableAt ℝ (fun y => (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst) y :=
      ((contDiff_roundConformalFactor.inv fun x => (roundConformalFactor_pos x).ne').smul ((orthogonalSumFst _ _).contDiff.comp (hsm u T.originChartIndex))).differentiable
        (by simp) y
    have h2 : (codiffSelfDualOperator Frame.stereographicSphere (adjointConnection (fun x => roundConformalFactor x • v.potential x))
        (fun y => roundConformalFactor y • ((roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst)) y).snd = 0 := by
      rw [← hf]; exact h1
    rw [codiffSelfDualOperator_snd_stereographicSphere _ _ y hd] at h2
    exact (smul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (roundConformalFactor_pos y).ne')
  · have h0 : ∀ y, u.1 T.originChartIndex y = 0 := fun y => configurationFibre_ext_of_fst_eq _ _ (h y)
    have h1 : ∀ y, y ≠ 0 → u.1 T.infinityChartIndex y = 0 := fun y hy => by
      rw [u.2.1.2 T.infinityChartIndex T.originChartIndex y ((mem_overlap_infinity_origin_iff_ne_zero T y).2 hy), h0, map_zero]
    have key : ∀ a : Fin 2, ∀ y, u.1 a y = 0 := by
      rw [Fin.forall_fin_two]
      refine ⟨h0, fun y => ?_⟩
      by_cases hy : y = 0
      · subst hy; exact apply_zero_of_continuous_of_eq_zero_of_ne_zero _ (hsm u T.infinityChartIndex).continuous h1
      · exact h1 y hy
    apply Subtype.ext; funext a y; exact key a y
  · let ζ : Γ.bundleData.bundle.adjointCocycle.smoothSections := ⟨(![ξ, ξ1] : T.toFiniteAtlas.LocalFamily (InfinitesimalGaugeAlgebra r s)), (sd.2.2.2.1 _).2 hξ⟩
    refine ⟨ζ, Γ.scaledSystem.infinitesimalAction 0 0 ζ, rfl, infinitesimalAction_toCompletedLevel hV hR ζ, fun y => ?_⟩
    have h1 := congrArg WithLp.fst ((gd.2.2.2.2.2.2 0 T.originChartIndex y (hU y)).2.2 ζ)
    rw [he, hA0] at h1
    rw [h1]
    show (roundConformalFactor y)⁻¹ • -covariantDeriv Frame.stereographicSphere (adjointConnection (fun x => roundConformalFactor x • v.potential x)) ξ y = _
    rw [covariantDeriv_stereographicSphere, smul_neg, smul_smul, inv_mul_cancel₀ (roundConformalFactor_pos y).ne', one_smul]

instance instFactTangentSpaceSystem
    [Fact ClutchedBundleFlatCorrespondence] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact MetricConformalChange] [Fact GaugeConformalChange]
    [Fact CodiffSelfDualIdentities] [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact EllipticRegularityBootstrap] : Fact LinearizationOnSmoothSections := ⟨tangentSpaceCorrespondence_holds⟩

end MonopoleEquations
