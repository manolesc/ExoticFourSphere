import MonopoleEquations.ProductDecompositionDegree.CodiffSelfDualEllipticity
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations.LinearizedDeformationComplex
open MonopoleEquations InnerProductScale

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem eq_zero_of_codiffSelfDualOperator_eq_zero (hE : ContinuousExtensionProperties) (hM : LocalOperatorsExist) (hCA : HasSmoothSectionCalculus) (hCo : HasMetricConnectionCalculus) (hDR : ExistsOperatorsWithSymbols) (hCE : OperatorsWithSymbolElliptic)
    (hCP : BundlePairAxioms) (hCoE : ExistsCoordinateScale) (hMH : HasEquivariantBundleMaps) (hHS : HypoellipticConsequences) (hL : CompletedSpaceExtensionExists) (hBA : HasAssociatedBundleCocycles)
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B) (hNo : M.NoHarmonicOneForms)
    {σb : InnerProductScale (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections} (hσb : IsEquivalentToCoordinateNorm σb) {σy : InnerProductScale (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections}
    (hσy : IsEquivalentToCoordinateNorm σy) {σl : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections} (hσl : IsEquivalentToCoordinateNorm σl)
    {dP : σb.CompletedLevel (7 + 1) →L[ℝ] σy.CompletedLevel 7} {dS : σb.CompletedLevel (7 + 1) →L[ℝ] σl.CompletedLevel 7}
    (hdP : ExtendsLocalOperator σb σy (7 + 1) 7 (fun u a x => (codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (u a) x).snd) dP)
    (hdS : ExtendsLocalOperator σb σl (7 + 1) 7 (fun u a x => (codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (u a) x).fst) dS) :
    ∀ b, dP b = 0 → dS b = 0 → b = 0 := by
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := (hCA M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hvb : (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle := (hCA M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).cotangentTensor_isOrthogonalCocycle htv
  have hvy : (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle := (hBA (B := B) (TransitionCocycle.trivial 𝒜 ℝ) hP).selfDualCocycle_isOrthogonalCocycle htv
  obtain ⟨σ', T, Ts, hσ', hv', hT, -, hell⟩ := exists_scale_elliptic_codiffSelfDual hCA hCo hDR hCE hCP hCoE hMH hP B M
  have hE1 := hell σb hσb
  obtain ⟨e1, he1⟩ := ((hL X 𝒜 ℝ _ σl htv hσl).2 _ _ σ' hv' hσ').1 inlScalar (trivial_hom_orthogonalSum_inl B) 7 7 le_rfl
  obtain ⟨e2, he2⟩ := ((hL X 𝒜 _ _ σy hvy hσy).2 _ _ σ' hv' hσ').1 inrSelfDual (selfDual_hom_orthogonalSum_inr B) 7 7 le_rfl
  have hid := ext_codiffSelfDualOperator_eq_add hE hM hv' hT (hE1.1.hasEllipticRegularity.isBoundedLinear 7) hdP hdS he1 he2
  intro b h1 h2
  have h0 : σb.continuousExtension σ' (7 + 1) 7 T b = σ'.toCompletedLevel 7 0 := by
    rw [hid, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, h1, h2, map_zero, map_zero, map_zero, add_zero]
  obtain ⟨u, hu, hTu⟩ := (hHS _ σb _ σ' 1 T hE1.1.isAdmissible_left hE1.1.isAdmissible_right hE1.1.hasEllipticRegularity).1 7 b 0 h0
  have hz : u = 0 := by
    refine smoothSections_ext_of_eqOnTargets hM hvb fun a x hx => ?_
    have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (u.1 a) x = 0 := fun a x hx => by
      rw [← hT u a x hx, hTu]; rfl
    exact hNo u.1 u.2.1 hd a hx
  rw [← hu, hz, map_zero]

theorem exists_eq_smul_const_of_covDeriv_eq_zero [ConnectedSpace X] (hE : ContinuousExtensionProperties) (hM : LocalOperatorsExist) (hCA : HasSmoothSectionCalculus) (hCo : HasMetricConnectionCalculus) (hDR : ExistsOperatorsWithSymbols)
    (hCE : OperatorsWithSymbolElliptic) (hCP : BundlePairAxioms) (hCoE : ExistsCoordinateScale) (hMH : HasEquivariantBundleMaps) (hHS : HypoellipticConsequences) (hL : CompletedSpaceExtensionExists)
    (hDD : CodiffSelfDualIdentities) (hPS : ParallelSectionProperties)
    {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B)
    {σb : InnerProductScale (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections} (hσb : IsEquivalentToCoordinateNorm σb) {σl : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections} (hσl : IsEquivalentToCoordinateNorm σl)
    {d0 : σl.CompletedLevel (7 + 2) →L[ℝ] σb.CompletedLevel (7 + 1)}
    (hd0 : ExtendsLocalOperator σl σb (7 + 2) (7 + 1) (fun u a x => -covariantDeriv (M.frame a) (0 : Connection ℝ) (u a) x) d0)
    {u1 : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections} (hu1 : 𝒜.EqOnTargets u1.1 1) :
    ∀ f, d0 f = 0 → ∃ c : ℝ, f = c • σl.toCompletedLevel (7 + 2) u1 := by
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := (hCA M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hcn : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry (fun _ => 0) := (hCo M.frameGeometry).2.1
  have hvb : (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle := (hCA M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).cotangentTensor_isOrthogonalCocycle htv
  obtain ⟨σ', T, Ts, hσ', hv', -, hTs, hell⟩ := exists_scale_elliptic_codiffSelfDual hCA hCo hDR hCE hCP hCoE hMH hP B M
  have hE1 := (hell σb hσb).2
  obtain ⟨i9, hi9⟩ := ((hL X 𝒜 ℝ _ σl htv hσl).2 _ _ σ' hv' hσ').1 inlScalar (trivial_hom_orthogonalSum_inl B) (7 + 2) (7 + 1 + 1) le_rfl
  obtain ⟨p9, hp9⟩ := ((hL X 𝒜 _ _ σ' hv' hσ').2 ℝ _ σl htv hσl).1 (orthogonalSumFst ℝ (SelfDualTensor ℝ))
    (hCA M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).hom_orthogonalSumFst (7 + 1 + 1) (7 + 2) le_rfl
  have hid : σ'.continuousExtension σb (7 + 1 + 1) (7 + 1) (-Ts) ∘L i9 = d0 := by
    refine continuousLinearMap_ext_of_comp_toCompletedLevel hE σl (7 + 2) fun f => ?_
    obtain ⟨z, hz, ez⟩ := hi9 f
    obtain ⟨v, hv, ev⟩ := hd0 f
    rw [ContinuousLinearMap.comp_apply, ez, continuousExtension_apply_toCompletedLevel hE σ' σb _ _ _ (hE1.hasEllipticRegularity.isBoundedLinear (7 + 1)), ev]
    congr 1
    refine smoothSections_ext_of_eqOnTargets hM hvb fun a x hx => ?_
    have hU := (M.frame_isSmoothOn a).isOpen
    have hdf : DifferentiableAt ℝ (f.1 a) x :=
      ((f.2.1.1 a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hzev : z.1 a =ᶠ[𝓝 x] fun y => WithLp.toLp 2 (f.1 a y, (fun _ => (0 : SelfDualTensor ℝ)) y) :=
      eventuallyEq_of_eqOn_chart (G := M.frameGeometry) (hz a) hx
    have heq := (hDD.neg_firstOrderOperator_adjoint_eq (M.frame a) (0 : Connection ℝ) (f.1 a) (fun _ => (0 : SelfDualTensor ℝ)) x hdf
      (differentiableAt_const _)).1
    simp only [map_zero, divergence_zero, smul_zero, sub_zero] at heq
    rw [LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply, Pi.neg_apply, hTs z a x hx,
      firstOrderOperator_congr hzev, hv a hx]
    beta_reduce
    rw [← heq, neg_neg]
  have hpi : ∀ f, p9 (i9 f) = f := by
    have : p9 ∘L i9 = ContinuousLinearMap.id ℝ _ := by
      refine continuousLinearMap_ext_of_comp_toCompletedLevel hE σl (7 + 2) fun f => ?_
      obtain ⟨z, hz, ez⟩ := hi9 f
      obtain ⟨y, hy, ey⟩ := hp9 z
      rw [ContinuousLinearMap.comp_apply, ez, ey, ContinuousLinearMap.id_apply]
      congr 1
      refine smoothSections_ext_of_eqOnTargets hM htv fun a x hx => ?_
      have h1 := hy a hx
      have h2 := hz a hx
      simp only at h1 h2
      rw [h1, h2]; rfl
    intro f; exact congrArg (fun L => L f) this
  intro f hf
  have h0 : σ'.continuousExtension σb (7 + 1 + 1) (7 + 1) (-Ts) (i9 f) = σb.toCompletedLevel (7 + 1) 0 := by
    rw [← ContinuousLinearMap.comp_apply, hid, hf, map_zero]
  obtain ⟨w, hw, -⟩ := (hHS _ σ' _ σb 1 (-Ts) hE1.isAdmissible_left hE1.isAdmissible_right hE1.hasEllipticRegularity).1 (7 + 1) (i9 f) 0 h0
  obtain ⟨y, -, ey⟩ := hp9 w
  have hfy : f = σl.toCompletedLevel (7 + 2) y := by rw [← hpi f, ← hw, ey]
  obtain ⟨v, hv, ev⟩ := hd0 y
  have hvz : v = 0 := injective_toCompletedLevel hE σb (7 + 1) (by rw [← ev, ← hfy, hf, map_zero])
  have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, (M.frameGeometry.frame a).directionalDeriv i (y.1 a) x = 0 := by
    intro a x hx i
    have h1 := hv a hx
    rw [hvz] at h1
    have hc : covariantDeriv (M.frame a) (0 : Connection ℝ) (y.1 a) x = 0 := by
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at h1
      exact neg_eq_zero.1 h1.symm
    have := congrArg (fun t : CotangentTensor ℝ => t i) hc
    have h2 : (M.frame a).directionalDeriv i (y.1 a) x = 0 := by simpa [covariantDeriv, covariantDerivAlong] using this
    exact h2
  have hfun : 𝒜.IsCompatible y.1 := fun a b x hx => by simpa [TransitionCocycle.trivial] using y.2.1.2 a b x hx
  obtain ⟨c, hc⟩ := (hPS M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (fun _ => 0) htv hcn).1 y.1 hfun y.2.1.1 hd
  refine ⟨c, ?_⟩
  have hy : y = c • u1 := smoothSections_ext_of_eqOnTargets hM htv fun a x hx => by
    rw [hc a x hx, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, hu1 a hx]; simp
  rw [hfy, hy, map_smul]
end
end MonopoleEquations.LinearizedDeformationComplex
