import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExtensionTermDecomposition
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)

theorem exists_hasDirectionalDeriv_extensionTerm (hMk : LocalOperatorsExist) (hK : BundleCocyclesOrthogonal) (hMA : IntegralPropertiesHold) (hBA : HasAssociatedBundleCocycles) (hP : P.IsQuaternionicUnitary) (𝒮 : B.ScaledSystem)
    (h𝒮 : 𝒟.IsGeometric 𝒮) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P)
    {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections} {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace E.numConstraints} (hσ : 𝒟.IsGeometricExtension E σ κ) (t : ℝ)
    (u v : B.configCocycle.smoothSections) :
    ∃ F' : B.equationCocycle.smoothSections, 𝒮.equationScale.HasDirectionalDerivAtLevelZero (σ t) u v F' ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, F'.1 a x = WithLp.toLp 2
      (P.scaledMomentMap (𝒟.coupling t) (u.1 a x).snd (v.1 a x).snd + P.scaledMomentMap (𝒟.coupling t) (v.1 a x).snd (u.1 a x).snd -
        P.scaledMomentMap (𝒟.coupling t) (E.weightOperator (E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) (v.1 a x).snd) (u.1 a x).snd -
        P.scaledMomentMap (𝒟.coupling t) (E.weightOperator (E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) (u.1 a x).snd) (v.1 a x).snd -
        P.scaledMomentMap (𝒟.coupling t) (E.weightDeriv (𝒟.metric t) (𝒟.configuration t u.1) v.1 (u.1 a x).snd) (u.1 a x).snd, 0) := by
  obtain ⟨hX, -⟩ := hK X 𝒜 r s V P hP B
  obtain ⟨T0, hT0'⟩ := exists_linearMap_apply_eq_snd_of_equivariant hMk hX (ContinuousLinearMap.id ℝ V) (fun k w => rfl)
  have hT0 : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T0 u).1 a x = WithLp.toLp 2 (0, (u.1 a x).snd) := hT0'
  choose T hT using fun β => exists_linearMap_apply_eq_snd_of_equivariant hMk hX (E.blockProjection β) (fun k w => map_positiveAction_of_isEquivariantProjection (hE.blocks.isEquivariantProjection β) k w)
  set n : ℝ → Fin E.numBlocks → ℝ := fun s => E.blockSqNorms (𝒟.metric t) (𝒟.configuration t (u + s • v).1) with hn_def
  set n0 := E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1) with hn0_def
  set dn := E.blockSqNormsDeriv (𝒟.metric t) (𝒟.configuration t u.1) v.1 with hdn_def
  have hn : HasDerivAt n dn 0 := hasDerivAt_blockSqNorms 𝒟 hMA hBA hP hE t u v
  have h0 : n 0 = n0 := by simp [n, n0]
  have hd : DifferentiableAt ℝ E.blockWeight n0 := (hE.contDiff_weight_constraint.1.differentiable (by simp)).differentiableAt
  have ha : HasDerivAt (fun s => E.blockWeight (n s)) (fderiv ℝ E.blockWeight n0 dn) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hn h0.symm
  have hf : ∀ β, HasDerivAt (fun s => E.blockWeight (n s) β) (fderiv ℝ E.blockWeight n0 dn β) 0 := fun β =>
    (hasDerivAt_pi.1 ha) β
  set Q := 𝒮.quadraticTerm t with hQ_def
  let F' : B.equationCocycle.smoothSections := (0 : ℝ) • Q (T0 u) (T0 u) + (-1 : ℝ) • (Q (T0 u) (T0 v) + Q (T0 v) (T0 u)) +
    ∑ β, (fderiv ℝ E.blockWeight n0 dn β • Q (T β u) (T0 u) + E.blockWeight n0 β • (Q (T β u) (T0 v) + Q (T β v) (T0 u)))
  refine ⟨F', ?_, ?_⟩
  · unfold InnerProductScale.HasDirectionalDerivAtLevelZero
    have e : (fun s : ℝ => 𝒮.equationScale.toCompletedLevel 0 (σ t (u + s • v))) = fun s =>
        𝒮.equationScale.toCompletedLevel 0 ((fun _ : ℝ => (-1 : ℝ)) s • Q (T0 u + s • T0 v) (T0 u + s • T0 v)) +
          ∑ β, 𝒮.equationScale.toCompletedLevel 0 ((fun s => E.blockWeight (n s) β) s • Q (T β u + s • T β v) (T0 u + s • T0 v)) := by
      funext s
      rw [extensionTerm_eq_neg_quadratic_add_sum 𝒟 𝒮 h𝒮 hσ t T0 hT0 T hT (u + s • v)]
      simp only [map_add, map_smul, map_sum, n]
      rfl
    rw [e]
    have h1 := hasDerivAt_smul_bilinear_of_hasDerivAt 𝒮.equationScale Q (hasDerivAt_const (0 : ℝ) (-1 : ℝ)) (T0 u) (T0 v) (T0 u) (T0 v)
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun β (_ : β ∈ Finset.univ) =>
      hasDerivAt_smul_bilinear_of_hasDerivAt 𝒮.equationScale Q (hf β) (T β u) (T β v) (T0 u) (T0 v)
    refine (h1.add h2).congr_deriv ?_
    simp only [F', map_add, map_smul, map_sum, h0]
  · intro a x hx
    have hQ : ∀ y y' : B.configCocycle.smoothSections, (Q y y').1 a x = P.equationQuadraticPart (𝒟.coupling t) (y.1 a x) (y'.1 a x) :=
      fun y y' => h𝒮.quadraticTerm_apply t y y' a x hx
    simp only [F', Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, hQ, hT0 _ a x hx, hT _ _ a x hx, equationQuadraticPart_toLp_zero]
    apply orthogonalSum_ext
    · simp only [WithLp.add_fst, WithLp.smul_fst, fst_sum, fst_toLp, BlockWeightedExtension.weightOperator, BlockWeightedExtension.weightDeriv,
        ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
        scaledMomentMap_sum_left, scaledMomentMap_smul_left]
      simp only [smul_neg, smul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_smul, one_smul,
        neg_neg, zero_smul, neg_add, neg_zero, zero_add]
      rw [← hn0_def, ← hdn_def]
      abel
    · simp [snd_sum]

end ExtendedConfigurationCorrespondence
end MonopoleEquations
