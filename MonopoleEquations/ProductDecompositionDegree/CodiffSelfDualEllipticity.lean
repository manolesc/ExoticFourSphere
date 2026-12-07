import MonopoleEquations.ProductDecompositionDegree.LinearizationFlatConnection
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations.LinearizedDeformationComplex
open MonopoleEquations InnerProductScale

theorem continuousExtension_apply_toCompletedLevel {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S'] (hE : ContinuousExtensionProperties)
    (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) := (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

def inlScalar : ℝ →L[ℝ] OrthogonalSum ℝ (SelfDualTensor ℝ) := orthogonalSumProd (ContinuousLinearMap.id ℝ ℝ) 0
def inrSelfDual : SelfDualTensor ℝ →L[ℝ] OrthogonalSum ℝ (SelfDualTensor ℝ) := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ (SelfDualTensor ℝ))
theorem inlScalar_apply (w : ℝ) : inlScalar w = WithLp.toLp 2 (w, 0) := rfl
theorem inrSelfDual_apply (w : SelfDualTensor ℝ) : inrSelfDual w = WithLp.toLp 2 (0, w) := rfl

theorem orthogonalSum_eq_fst_add_snd {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] (z : OrthogonalSum A B) : z = WithLp.toLp 2 (z.fst, 0) + WithLp.toLp 2 (0, z.snd) := by
  rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]; rfl

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem trivial_hom_orthogonalSum_inl {P : QuaternionicRepresentation r s V} (B : LiftedPrincipalBundle P 𝒜) :
    (TransitionCocycle.trivial 𝒜 ℝ).IsConstantBundleMap ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))) inlScalar := by
  intro a b x _
  ext1
  simp [inlScalar, orthogonalSumProd, TransitionCocycle.orthogonalSum, TransitionCocycle.trivial, orthogonalSumFst, orthogonalSumSnd]

theorem selfDual_hom_orthogonalSum_inr {P : QuaternionicRepresentation r s V} (B : LiftedPrincipalBundle P 𝒜) :
    (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsConstantBundleMap ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))) inrSelfDual := by
  intro a b x _
  ext1 w
  simp [inrSelfDual, orthogonalSumProd, TransitionCocycle.orthogonalSum, TransitionCocycle.trivial, orthogonalSumFst, orthogonalSumSnd]

theorem exists_scale_elliptic_codiffSelfDual (hCA : HasSmoothSectionCalculus) (hCo : HasMetricConnectionCalculus) (hDR : ExistsOperatorsWithSymbols) (hCE : OperatorsWithSymbolElliptic) (hCP : BundlePairAxioms)
    (hCoE : ExistsCoordinateScale) (hMH : HasEquivariantBundleMaps) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (M : CompatibleMetric B) :
    ∃ (σ' : InnerProductScale ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).smoothSections)
      (T : (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections →ₗ[ℝ] ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).smoothSections)
      (Ts : ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).smoothSections →ₗ[ℝ] (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections),
      IsEquivalentToCoordinateNorm σ' ∧ ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).IsOrthogonalCocycle ∧
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (u.1 a) x) ∧
      (∀ v a, ∀ x ∈ 𝒜.chartTarget a, (Ts v).1 a x =
        -covariantFirstOrderOperator (M.frame a) ((0 : Connection ℝ).orthogonalSum ((0 : Connection ℝ).selfDualTensor (M.frame a))) (codiffSelfDualSymbolAdjoint ℝ) (v.1 a) x) ∧
      ∀ σb : InnerProductScale (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections, IsEquivalentToCoordinateNorm σb → IsEllipticOrderOne σb σ' T ∧ IsEllipticOrderOne σ' σb (-Ts) := by
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := (hCA M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hcn : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry (fun _ => 0) := (hCo M.frameGeometry).2.1
  obtain ⟨hCv, hCav⟩ := (hCP X 𝒜 r s V P B M hP).2.2.1 ℝ (TransitionCocycle.trivial 𝒜 ℝ) htv
  obtain ⟨σ', hσ', -⟩ := (hCoE X 𝒜 _ _ hCv.isOrthogonalCocycle_target).1 M.frameGeometry
  obtain ⟨T, Ts, hRep, hT, hTs, -⟩ := (hDR X 𝒜 r s V P B M hP).2.2 ℝ (TransitionCocycle.trivial 𝒜 ℝ) (fun _ => 0) htv hcn
  have hcSD := (hMH M (TransitionCocycle.trivial 𝒜 ℝ) hP htv).selfDualTensor_isMetricConnection hcn
  have hcs := ((hCo M.frameGeometry).2.2 (TransitionCocycle.trivial 𝒜 ℝ) (fun _ => 0) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) _ htv hcn).orthogonalSum_isMetricConnection hcSD
  have hRepS : IsFirstOrderWithSymbol M.frameGeometry (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).adjoint.symbol (-Ts) := by
    refine ⟨fun a x => ∑ i, codiffSelfDualSymbolAdjoint ℝ i ∘L ((0 : Connection ℝ).orthogonalSum ((0 : Connection ℝ).selfDualTensor (M.frame a))) x i, ?_, ?_⟩
    · intro a
      have hs := (hcs.isMetricOn a).contDiffOn
      exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_pi.1 hs i)
    · intro v a x hx
      rw [LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply, Pi.neg_apply, hTs v a x hx, neg_neg]
      simp only [covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib, ContinuousLinearMap.coe_sum',
        Finset.sum_apply, ContinuousLinearMap.coe_comp', Function.comp_apply]
      rfl
  refine ⟨σ', T, Ts, hσ', hCv.isOrthogonalCocycle_target, hT, hTs, fun σb hσb => ⟨?_, ?_⟩⟩
  · exact ((hCE X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)) hCv).2 T hRep).2.1 σb σ' hσb hσ'
  · exact ((hCE X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair (TransitionCocycle.trivial 𝒜 ℝ)).adjoint hCav).2 (-Ts) hRepS).2.1 σ' σb hσ' hσb

theorem ext_codiffSelfDualOperator_eq_add (hE : ContinuousExtensionProperties) (hM : LocalOperatorsExist) {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B}
    {σb : InnerProductScale (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections} {σy : InnerProductScale (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections}
    {σl : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections} {σ' : InnerProductScale ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).smoothSections}
    (hv' : ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).IsOrthogonalCocycle)
    {T : (B.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).smoothSections →ₗ[ℝ] ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).smoothSections}
    (hT : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (u.1 a) x)
    (hbdd : σb.IsBoundedLinear σ' (7 + 1) 7 T)
    {dP : σb.CompletedLevel (7 + 1) →L[ℝ] σy.CompletedLevel 7} {dS : σb.CompletedLevel (7 + 1) →L[ℝ] σl.CompletedLevel 7}
    (hdP : ExtendsLocalOperator σb σy (7 + 1) 7 (fun u a x => (codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (u a) x).snd) dP)
    (hdS : ExtendsLocalOperator σb σl (7 + 1) 7 (fun u a x => (codiffSelfDualOperator (M.frame a) (0 : Connection ℝ) (u a) x).fst) dS)
    {e1 : σl.CompletedLevel 7 →L[ℝ] σ'.CompletedLevel 7} (he1 : ExtendsFibreMap σl σ' 7 7 inlScalar e1)
    {e2 : σy.CompletedLevel 7 →L[ℝ] σ'.CompletedLevel 7} (he2 : ExtendsFibreMap σy σ' 7 7 inrSelfDual e2) :
    σb.continuousExtension σ' (7 + 1) 7 T = e1 ∘L dS + e2 ∘L dP := by
  refine continuousLinearMap_ext_of_comp_toCompletedLevel hE σb (7 + 1) fun b => ?_
  rw [continuousExtension_apply_toCompletedLevel hE σb σ' _ _ T hbdd, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  obtain ⟨w1, hw1, f1⟩ := hdS b
  obtain ⟨w2, hw2, f2⟩ := hdP b
  rw [f1, f2]
  obtain ⟨z1, hz1, g1⟩ := he1 w1
  obtain ⟨z2, hz2, g2⟩ := he2 w2
  rw [g1, g2, ← map_add]
  congr 1
  refine smoothSections_ext_of_eqOnTargets hM hv' fun a x hx => ?_
  rw [hT b a x hx, Submodule.coe_add, Pi.add_apply, Pi.add_apply, hz1 a hx, hz2 a hx]
  have h1 := hw1 a hx
  have h2 := hw2 a hx
  simp only at h1 h2 ⊢
  rw [h1, h2, inlScalar_apply, inrSelfDual_apply]
  exact orthogonalSum_eq_fst_add_snd _

end
end MonopoleEquations.LinearizedDeformationComplex
