import MonopoleEquations.RoundFourSphere.LocalSliceLinearization
open scoped Topology NNReal ContDiff
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSlice

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem finiteDimensional_ker_and_isClosed_range_prod_projection [Fact KerFiniteRangeClosedOfEstimate] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (DF : X →L[ℝ] Y) (δ : X →L[ℝ] L') (n' : X →L[ℝ] Z) (R W : Submodule ℝ L') [CompleteSpace R]
    [FiniteDimensional ℝ W] (hTop : R.IsTopCompl W) (hT : IsFiniteIndex (DF.prod δ)) :
    FiniteDimensional ℝ (DF.prod (((R.projectionOntoL W hTop) ∘L δ).prod n')).ker ∧
    IsClosed ((DF.prod (((R.projectionOntoL W hTop) ∘L δ).prod n')).range : Set (Y × R × Z)) := by
  set p := R.projectionOntoL W hTop
  haveI := hT.finiteDimensional_ker
  obtain ⟨Pk, hPk⟩ := Submodule.ClosedComplemented.of_finiteDimensional (DF.prod δ).ker
  obtain ⟨C, C0, hC⟩ := LevelSetProjectionEstimate.exists_norm_le_norm_proj_add_mul_norm_apply (DF.prod δ) hT.isClosed_range Pk hPk
  have hsub : ∀ y, y - (p y : L') ∈ W := fun y => Submodule.sub_projection_mem hTop.isCompl y
  let q' : X →L[ℝ] W := (δ - R.subtypeL ∘L p ∘L δ).codRestrict W (fun x => hsub (δ x))
  let K : X →L[ℝ] ((DF.prod δ).ker × W) := Pk.prod q'
  have hK0 : IsCompactOperator (id : ((DF.prod δ).ker × W) → ((DF.prod δ).ker × W)) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  have hK : IsCompactOperator K := hK0.comp_clm K
  refine (Fact.out : KerFiniteRangeClosedOfEstimate) X (Y × R × Z) ((DF.prod δ).ker × W) _ K (1 + 2 * C) hK fun x => ?_
  have h1 := hC x
  have h2 : ‖(DF.prod δ) x‖ ≤ ‖DF x‖ + ‖δ x‖ := by
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
    exact max_le (by linarith [norm_nonneg (δ x)]) (by linarith [norm_nonneg (DF x)])
  have h3 : ‖δ x‖ ≤ ‖p (δ x)‖ + ‖q' x‖ := by
    have : δ x = (p (δ x) : L') + (q' x : L') := by
      change δ x = (p (δ x) : L') + (δ x - (p (δ x) : L')); abel
    calc ‖δ x‖ = ‖(p (δ x) : L') + (q' x : L')‖ := by rw [← this]
      _ ≤ ‖(p (δ x) : L')‖ + ‖(q' x : L')‖ := norm_add_le _ _
      _ = ‖p (δ x)‖ + ‖q' x‖ := rfl
  have h4 : ‖DF x‖ ≤ ‖(DF.prod ((p ∘L δ).prod n')) x‖ := by
    change ‖DF x‖ ≤ ‖(DF x, (p (δ x), n' x))‖
    rw [Prod.norm_def]; exact le_max_left _ _
  have h5 : ‖p (δ x)‖ ≤ ‖(DF.prod ((p ∘L δ).prod n')) x‖ := by
    change ‖p (δ x)‖ ≤ ‖(DF x, (p (δ x), n' x))‖
    rw [Prod.norm_def, Prod.norm_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h6 : ‖Pk x‖ ≤ ‖K x‖ := norm_fst_le (K x)
  have h7 : ‖q' x‖ ≤ ‖K x‖ := norm_snd_le (K x)
  have h8 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add h4 (h3.trans (add_le_add h5 h7)))) C0.le
  have h9 : 0 ≤ ‖(DF.prod ((p ∘L δ).prod n')) x‖ := norm_nonneg _
  have h10 : 0 ≤ ‖K x‖ := norm_nonneg _
  nlinarith

theorem exists_local_slice (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x₀ : X) (L0 : Submodule ℝ L)
    [CompleteSpace L0] (R : Submodule ℝ L') [CompleteSpace R] (p : L' →L[ℝ] R)
    (hbij : Function.Bijective (p ∘L 𝒢.gaugeFixing t x₀ ∘L 𝒢.infinitesimalAction t x₀ ∘L L0.subtypeL)) :
    ∃ ξf : X → L0, (∀ᶠ x in 𝓝 x₀, p (𝒢.gaugeFixing t x₀ (𝒢.action t (𝒢.expMap (ξf x)) x - x₀)) = 0) ∧
      Tendsto (fun x => 𝒢.action t (𝒢.expMap (ξf x)) x) (𝓝 x₀) (𝓝 x₀) := by
  set δ := 𝒢.gaugeFixing t x₀
  let a : L0 × X → X := fun z => 𝒢.action t (𝒢.expMap (z.1 : L)) z.2
  have hac : ContDiff ℝ ∞ a :=
    (contDiff_action_expMap 𝒢 hP t).comp (L0.subtypeL.contDiff.prodMap contDiff_id)
  let J : (L0 × X) →L[ℝ] X := ((𝒢.infinitesimalAction t x₀).coprod (ContinuousLinearMap.id ℝ X)) ∘L
      (L0.subtypeL.prodMap (ContinuousLinearMap.id ℝ X))
  have had : HasFDerivAt a J (0, x₀) := by
    have h := hasFDerivAt_action_expMap 𝒢 hP t x₀
    have h' := (L0.subtypeL.prodMap (ContinuousLinearMap.id ℝ X)).hasFDerivAt (x := ((0 : L0), x₀))
    exact h.comp (0, x₀) h'
  let Ψ : L0 × X → R × X := fun z => (p (δ (a z - x₀)), z.2)
  let Ψ' : (L0 × X) →L[ℝ] (R × X) := ((p ∘L δ) ∘L J).prod (ContinuousLinearMap.snd ℝ L0 X)
  have hΨd : HasFDerivAt Ψ Ψ' (0, x₀) := by
    have h1 : HasFDerivAt (fun z => p (δ (a z - x₀))) ((p ∘L δ) ∘L J) (0, x₀) :=
      (p ∘L δ).hasFDerivAt.comp (0, x₀) (had.sub_const x₀)
    exact h1.prodMk hasFDerivAt_snd
  have hΨc : ContDiff ℝ ∞ Ψ :=
    ((p ∘L δ).contDiff.comp (hac.sub contDiff_const)).prodMk contDiff_snd
  have hΨs : HasStrictFDerivAt Ψ Ψ' (0, x₀) := by
    have := (hΨc.contDiffAt (x := ((0 : L0), x₀))).hasStrictFDerivAt (by simp)
    rwa [hΨd.fderiv] at this
  set B := p ∘L 𝒢.gaugeFixing t x₀ ∘L 𝒢.infinitesimalAction t x₀ ∘L L0.subtypeL with hB
  have hΨ'a : ∀ ξ v, Ψ' (ξ, v) = (B ξ + p (δ v), v) := by
    intro ξ v
    simp [Ψ', J, B, δ, map_add]
  have hker : Ψ'.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨ξ, v⟩ h
    have h' : Ψ' (ξ, v) = 0 := h
    rw [hΨ'a] at h'
    have hv : v = 0 := congrArg Prod.snd h'
    subst hv
    have hξ : B ξ = B 0 := by simpa using congrArg Prod.fst h'
    rw [hbij.1 hξ]; rfl
  have hrange : Ψ'.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨r, v⟩
    obtain ⟨ξ, hξ⟩ := hbij.2 (r - p (δ v))
    refine ⟨(ξ, v), ?_⟩
    change Ψ' (ξ, v) = (r, v)
    rw [hΨ'a, hξ, sub_add_cancel]
  let Ψe : (L0 × X) ≃L[ℝ] (R × X) := ContinuousLinearEquiv.ofBijective Ψ' hker hrange
  have hΨs' : HasStrictFDerivAt Ψ (Ψe : (L0 × X) →L[ℝ] (R × X)) (0, x₀) := by
    rwa [ContinuousLinearEquiv.coe_ofBijective]
  have hΨ0 : Ψ (0, x₀) = (0, x₀) := by
    simp [Ψ, a, action_expMap_zero 𝒢 hP]
  let s := hΨs'.localInverse Ψ Ψe (0, x₀)
  have hcont : Continuous fun x : X => ((0 : R), x) := continuous_const.prodMk continuous_id
  have hT : Tendsto (fun x : X => ((0 : R), x)) (𝓝 x₀) (𝓝 (Ψ (0, x₀))) := by
    rw [hΨ0]; exact hcont.tendsto x₀
  refine ⟨fun x => (s (0, x)).1, ?_, ?_⟩
  · filter_upwards [hT.eventually hΨs'.eventually_right_inverse] with x hx
    have h2 : (s (0, x)).2 = x := congrArg Prod.snd hx
    have h1 := congrArg Prod.fst hx
    change p (δ (a (s (0, x)) - x₀)) = 0 at h1
    have h3 : a (s (0, x)) = 𝒢.action t (𝒢.expMap ((s (0, x)).1 : L)) x := by
      change 𝒢.action t (𝒢.expMap ((s (0, x)).1 : L)) (s (0, x)).2 = _
      rw [h2]
    rwa [h3] at h1
  · have hs : Tendsto (fun x : X => s ((0 : R), x)) (𝓝 x₀) (𝓝 ((0 : L0), x₀)) :=
      hΨs'.localInverse_tendsto.comp hT
    have h1 : Tendsto (fun x : X => (((s ((0 : R), x)).1 : L0), x)) (𝓝 x₀) (𝓝 ((0 : L0), x₀)) :=
      (continuous_fst.tendsto _ |>.comp hs).prodMk_nhds tendsto_id
    have h2 := (hac.continuous.tendsto ((0 : L0), x₀)).comp h1
    have h3 : a ((0 : L0), x₀) = x₀ := by simp [a, action_expMap_zero 𝒢 hP]
    rw [h3] at h2
    exact h2

end LocalSlice
end MonopoleEquations
