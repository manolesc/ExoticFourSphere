import MonopoleEquations.ThickenedFiniteIndexSystems.ExtendedLevelInclusion
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open ThickeningData ExtendedLevelInclusion

theorem thickenedZeroSetDescription_holds [Fact ThickeningCompletionIsAdmissible] [Fact ThickeningCompletionSmoothValues] [Fact ExtendedThickeningZerosTransverse] [Fact ExtendedThickeningZerosSmooth] [Fact ThickeningCompletionFiniteIndexProperties]
    [Fact ConstraintExtensionIsAdmissible] [Fact CompletedPerturbationIsAdmissible] [Fact ScaledSystemAdmissible] [Fact LevelCompletionGaugeRegularity] [Fact ThickeningIsAdmissible] : ThickenedZeroSetDescription := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 h𝒮 k hk J G _ 𝒢 val hR q σ κ hE SW SP _ _ _ _ N Θ hΘ
    O₀ O₁ ε r T hT ix hJ h0 h1 h01 hε hG 𝒢' T'
  have hAdm := (Fact.out : ScaledSystemAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  have h𝒢V : 𝒢.IsAdmissible := hAdm.2 hJ
  have hEP := (Fact.out : CompletedPerturbationIsAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hE
  have hExt := (Fact.out : ConstraintExtensionIsAdmissible) _ _ _ _ _ 𝒢 h𝒢V q (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁ h1
    (isEquivariantPerturbation_mono 𝒢 hEP.1 (subset_univ _)) hEP.2.1.contDiffOn (fun t x g _ => hEP.2.2.1 t x g)
  have hTV := (Fact.out : ThickeningCompletionIsAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT hJ h0 hε
  have hTO : T.domain ⊆ O₁ := fun z hz => h01 (by rw [hT.domain_eq] at hz; exact hz.1)
  have hsl : ∀ g ξ, Θ.constraintProjection k ix (T.extensionAction g ξ) = Θ.constraintProjection k ix ξ := by
    intro g ξ
    simp only [ThickeningData.constraintProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hT.extensionAction_eq]
  have hT'V : T'.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢' r := hExt.2.2.2.2 _ _ T r (Θ.constraintProjection k ix) hTV hTO hsl
  have hVal := (Fact.out : ThickeningCompletionSmoothValues) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  have hzero := (Fact.out : ExtendedThickeningZerosTransverse) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hE SW SP N Θ hΘ O₀ O₁ ε r T
    hT ix
  have hB2 := (Fact.out : ExtendedThickeningZerosSmooth) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hE SW SP N Θ hΘ O₀ O₁ ε r T
    hT ix
  have hFr := (Fact.out : ThickeningCompletionFiniteIndexProperties) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  have hGa := (Fact.out : LevelCompletionGaugeRegularity) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  have hEnl := (Fact.out : ThickeningIsAdmissible) _ _ _ _ _ 𝒢' hExt.1 _ _ T' r hT'V
  have hOT : ∀ t u, (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ O₀ → t ∈ J → 𝒮.IsIrreducible t u → Function.Surjective (Θ.kernelOperator t u) →
      InnerProductScale.algebraicIndex (Θ.operator.baseOperator t) + 2 * (N : ℤ) = r → (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ T.domain := by
    intro t u hO hJt hIrr hs hind
    have hs' := ((hVal t u).2.2.1).2 hs
    rw [hT.domain_eq]
    exact ⟨hO, (hGa.2 t u).2 ⟨hJt, hIrr⟩, hs',
      finrank_ker_eq_of_surjective_of_index_eq _ hs' r (by rw [(hFr.2.2.2.1 t _).2]; exact hind)⟩
  refine ⟨hExt.1, hExt.2.1 hAdm.1, hT'V, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u ξ
    constructor
    · rintro ⟨⟨hO, hip, -⟩, hF⟩
      refine ⟨?_, (hzero t u ξ).1.1 hF, ?_⟩
      · have hO' : (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ T.domain := hO
        rw [hT.domain_eq] at hO'
        exact hO'.1
      · have hip' : T.innerProduct t (Θ.toExtendedLevel k ξ) (Θ.toExtendedLevel k ξ) < T.radius ^ 2 := hip
        rwa [((hVal t u).1 ξ).2.2 ξ, hT.radius_eq] at hip'
    · intro hRg
      obtain ⟨hJt, hIrr, hs, hind, htr⟩ := hG t u ξ hRg
      have hΩ := (hGa.2 t u).2 ⟨hJt, hIrr⟩
      refine ⟨⟨hOT t u hRg.1 hJt hIrr hs hind, ?_, (hzero t u ξ).2 hΩ htr⟩, (hzero t u ξ).1.2 hRg.2.1⟩
      show T.innerProduct t (Θ.toExtendedLevel k ξ) (Θ.toExtendedLevel k ξ) < T.radius ^ 2
      rw [((hVal t u).1 ξ).2.2 ξ, hT.radius_eq]
      exact hRg.2.2
  · rintro ⟨t, x, ζ⟩ ⟨⟨hO, -, -⟩, hF⟩
    have hO' : (t, x) ∈ T.domain := hO
    rw [hT.domain_eq] at hO'
    obtain ⟨γ, u, ξ, hx, hζ⟩ := (hB2 t x ζ hF).2 hO'.2.1
    exact ⟨γ, u, ξ, Prod.ext hx hζ⟩
  · intro t x hx0 hZ
    obtain ⟨⟨hΩ, -⟩, hF⟩ := hZ
    have hF' : (𝒢.fieldEquation t x + completedPerturbation 𝒮 k σ t x, 𝒮.configScale.smoothExtensionInto (k + 1) κ t x) = 0 := hF
    obtain ⟨hF1, hF2⟩ := Prod.mk_eq_zero.1 hF'
    obtain ⟨γ, u, hγ⟩ := hEP.2.2.2.2 t x hΩ hF1
    have hΩu : (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ 𝒢.domain := hγ ▸ h𝒢V.act_mem_domain t x γ hΩ
    have hOu : (t, 𝒮.configScale.toCompletedLevel (k + 1) u) ∈ O₀ := hγ ▸ h0.2 t x γ hx0
    have hZ2 : Θ.IsExtendedZero 𝒮 σ κ ix t u 0 := by
      refine ⟨?_, ?_, ?_⟩
      · have h3 : 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u + σ t u) = 0 := by
          rw [← hEP.2.2.2.1, ← hγ, h𝒢V.equation_act t x γ hΩ, hEP.1.apply_action_eq t x γ (mem_univ _), ← map_add, hF1,
            map_zero]
        have h4 : 𝒮.equation t u + σ t u = 0 := toCompletedLevel_injective _ _ (by rw [h3, map_zero])
        rw [h4]
        simp [ThickeningData.perturbation]
      · simp [ThickeningData.kernelOperator]
      · intro j
        have h5 : κ t u = 0 := by
          rw [← smoothExtensionInto_toCompletedLevel 𝒮.configScale (k + 1) κ hE.constraint_extendsSmoothly (by omega) t u, ← hγ, hEP.2.2.1, hF2]
        rw [h5]
        simp
    have hip0 : Θ.innerProduct t 0 0 = 0 := by simp [ThickeningData.innerProduct]
    have hRg : Θ.IsRegularRegionPoint 𝒮 σ κ ix k O₀ ε t u 0 := ⟨hOu, hZ2, by rw [hip0]; exact pow_pos hε 2⟩
    obtain ⟨hJt, hIrr, hs, hind, htr⟩ := hG t u 0 hRg
    have hOTu := hOT t u hOu hJt hIrr hs hind
    have hxγ : 𝒢.action t γ⁻¹ (𝒮.configScale.toCompletedLevel (k + 1) u) = x := by
      rw [← hγ, ← h𝒢V.act_mul, inv_mul_cancel, h𝒢V.act_one]
    have hOTx : (t, x) ∈ T.domain := hxγ ▸ hTV.action_mem_domain t _ γ⁻¹ hOTu
    refine ⟨hOTx, ?_⟩
    have hΩ' : (t, (𝒮.configScale.toCompletedLevel (k + 1) u, (0 : Θ.ExtendedLevel k))) ∈ (T'.toGaugeSystem 𝒢').domain := by
      refine ⟨hOTu, ?_, ?_⟩
      · show T.innerProduct t 0 0 < T.radius ^ 2
        simp only [map_zero]
        rw [hT.radius_eq]
        exact pow_pos hε 2
      · have := (hzero t u 0).2 hΩu htr
        rwa [toExtendedLevel_zero] at this
    have hmem := hEnl.1.act_mem_domain t _ γ⁻¹ hΩ'
    have he : (T'.toGaugeSystem 𝒢').action t γ⁻¹ (𝒮.configScale.toCompletedLevel (k + 1) u, (0 : Θ.ExtendedLevel k)) = (x, 0) := by
      show (𝒢.action t γ⁻¹ (𝒮.configScale.toCompletedLevel (k + 1) u), T.extensionAction γ⁻¹ 0) = (x, 0)
      rw [hxγ, map_zero]
    rwa [he] at hmem
  · intro t γ u ξ u' ξ' h
    have h' : (𝒢.action t γ (𝒮.configScale.toCompletedLevel (k + 1) u), T.extensionAction γ (Θ.toExtendedLevel k ξ)) =
        (𝒮.configScale.toCompletedLevel (k + 1) u', Θ.toExtendedLevel k ξ') := h
    obtain ⟨g, hg, hv, hu⟩ := hGa.1 t γ u u' (Prod.mk.inj h').1
    refine ⟨g, hg, hv, hu.symm, toExtendedLevel_injective Θ k ?_⟩
    rw [← (Prod.mk.inj h').2, (hVal t u).2.2.2.1 g γ ξ hv]
    rfl
  · intro t u φ hφ
    obtain ⟨hrange, hip⟩ := hφ
    have hrange' : φ.range = (T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u)).ker := hrange
    have hker : ∀ a, T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u) (φ (EuclideanSpace.single a 1)) = 0 := by
      intro a
      have : φ (EuclideanSpace.single a 1) ∈ (T.kernelOperator t (𝒮.configScale.toCompletedLevel (k + 1) u)).ker := by
        rw [← hrange']
        exact LinearMap.mem_range_self _ _
      exact this
    have hex : ∀ a, ∃ ξ, Θ.toExtendedLevel k ξ = φ (EuclideanSpace.single a 1) := fun a =>
      (hVal t u).2.1 _ 0 (by rw [hker a, map_zero])
    choose χ hχ using hex
    have hP : ∀ a, Θ.kernelOperator t u (χ a) = 0 := fun a => toCompletedLevel_injective _ _ (by
      rw [← ((hVal t u).1 (χ a)).1, hχ a, hker a, map_zero])
    refine ⟨χ, hχ, hP, ?_, ?_⟩
    · intro a b
      rw [← ((hVal t u).1 (χ a)).2.2 (χ b), hχ, hχ]
      refine (hip _ _).trans ?_
      by_cases h : a = b
      · subst h
        simp
      · simp [EuclideanSpace.inner_single_left, h]
    · intro ξ hξ
      have hk : Θ.toExtendedLevel k ξ ∈ φ.range := by
        rw [hrange']
        show T.kernelOperator t _ (Θ.toExtendedLevel k ξ) = 0
        rw [((hVal t u).1 ξ).1, hξ, map_zero]
      obtain ⟨v, hv⟩ := LinearMap.mem_range.1 hk
      have hsum : ξ = ∑ a, v a • χ a := by
        apply toExtendedLevel_injective Θ k
        rw [← toExtendedLevelLinearMap_apply, ← toExtendedLevelLinearMap_apply, map_sum]
        simp only [map_smul, toExtendedLevelLinearMap_apply, hχ]
        rw [← hv]
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr v]
        simp [map_sum, map_smul]
      rw [hsum]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

instance instFactThickenedZeroSetDescription
    [Fact ThickeningCompletionIsAdmissible] [Fact ThickeningCompletionSmoothValues] [Fact ExtendedThickeningZerosTransverse] [Fact ExtendedThickeningZerosSmooth] [Fact ThickeningCompletionFiniteIndexProperties]
    [Fact ConstraintExtensionIsAdmissible] [Fact CompletedPerturbationIsAdmissible] [Fact ScaledSystemAdmissible] [Fact LevelCompletionGaugeRegularity] [Fact ThickeningIsAdmissible] : Fact ThickenedZeroSetDescription :=
  ⟨thickenedZeroSetDescription_holds⟩

end MonopoleEquations
