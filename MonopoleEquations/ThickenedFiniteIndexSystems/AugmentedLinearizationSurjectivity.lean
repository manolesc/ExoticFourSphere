import MonopoleEquations.ThickenedFiniteIndexSystems.AugmentedFieldEquation
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace AugmentedLinearizationSurjectivity
open InnerProductScale ThickeningData

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N q : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ O₁ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)} {σ : ℝ → SX → SY}
  {κ : ℝ → SX → RealCoordinateSpace q} {ix : Fin q → Fin N}
  [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ThickeningCompletionSmoothValues] [Fact ThickeningCompletionFiniteIndexProperties] [Fact CompletedPerturbationIsAdmissible] [Fact SmoothExtensionClosedUnderOperations]
  [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex] [Fact LevelCompletionGlobalAxioms] [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal]

lemma fderiv_fieldEquation_augment_surjective (h𝒮 : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hok : ThickeningData.IsAdmissibleAugmentation 𝒮 σ κ)
    (hΘ : Θ.IsAdmissible 𝒮) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) (t : ℝ) (u : SX) (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N)
    (htr : Θ.IsExtendedTransverse 𝒮 σ κ ix t u ξ) : Function.Surjective
      (fderiv ℝ ((T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t)
        (𝒮.configScale.toCompletedLevel (k + 1) u, Θ.toExtendedLevel k ξ)) := by
  have stv := (Fact.out : ThickeningCompletionSmoothValues) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  have stf := (Fact.out : ThickeningCompletionFiniteIndexProperties) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR SW SP N Θ hΘ O₀ ε r T hT
  have ep := (Fact.out : CompletedPerturbationIsAdmissible) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hok
  have sv := (Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  have sf := (Fact.out : LevelCompletionFiniteIndex) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  have pre := (Fact.out : LevelCompletionGlobalAxioms) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  set x0 := 𝒮.configScale.toCompletedLevel (k + 1) u with hx0
  set ζ0 := Θ.toExtendedLevel k ξ with hζ0
  have dF : Differentiable ℝ (𝒢.fieldEquation t) :=
    (pre.contDiff_fieldEquation.differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id)
  have dev : Differentiable ℝ (T.perturbation t) :=
    (stf.2.1.differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id)
  have dP : Differentiable ℝ (T.kernelOperator t) :=
    (stf.1.differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id)
  have dσ : Differentiable ℝ (completedPerturbation 𝒮 k σ t) :=
    ((contDiffOn_univ.mp ep.1.contDiffOn).differentiable (by simp)).comp
      ((differentiable_const t).prodMk differentiable_id)
  have dκ : Differentiable ℝ (𝒮.configScale.smoothExtensionInto (k + 1) κ t) :=
    (ep.2.1.differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id)
  have hb1 : HasFDerivAt (fun y => T.perturbation t y ζ0)
      ((T.perturbation t x0).comp (0 : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] Θ.ExtendedLevel k) + (fderiv ℝ (T.perturbation t) x0).flip ζ0) x0 :=
    (dev x0).hasFDerivAt.clm_apply (hasFDerivAt_const ζ0 x0)
  have hd1 : HasFDerivAt (fun y => T.kernelOperator t y ζ0)
      ((T.kernelOperator t x0).comp (0 : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] Θ.ExtendedLevel k) + (fderiv ℝ (T.kernelOperator t) x0).flip ζ0) x0 :=
    (dP x0).hasFDerivAt.clm_apply (hasFDerivAt_const ζ0 x0)
  have hbs := hb1.sub (dσ x0).hasFDerivAt
  have hb : IsFiniteRankLimit ((T.perturbation t x0).comp (0 : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] Θ.ExtendedLevel k) + (fderiv ℝ (T.perturbation t) x0).flip ζ0 - fderiv ℝ (completedPerturbation 𝒮 k σ t) x0) :=
    isFiniteRankLimit_sub (by rw [← hb1.fderiv]; exact (stf.2.2.2.2.1 t x0 ζ0).2.1) (ep.1.isFiniteRankLimit_fderiv t x0 (Set.mem_univ _))
  have hd : IsFiniteRankLimit ((T.kernelOperator t x0).comp (0 : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] Θ.ExtendedLevel k) + (fderiv ℝ (T.kernelOperator t) x0).flip ζ0) := by
    rw [← hd1.fderiv]; exact (stf.2.2.2.2.1 t x0 ζ0).2.2
  have hΦ : HasFDerivAt ((T.augment (Θ.constraintProjection k ix)).fieldEquation (𝒢.perturbAndAugment (completedPerturbation 𝒮 k σ) (𝒮.configScale.smoothExtensionInto (k + 1) κ) O₁) t)
      (linearization (fderiv ℝ (𝒢.fieldEquation t) x0)
        ((T.perturbation t x0).comp (0 : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] Θ.ExtendedLevel k) + (fderiv ℝ (T.perturbation t) x0).flip ζ0 -
          fderiv ℝ (completedPerturbation 𝒮 k σ t) x0) (T.perturbation t x0) (fderiv ℝ (𝒮.configScale.smoothExtensionInto (k + 1) κ t) x0) (Θ.constraintProjection k ix)
        ((T.kernelOperator t x0).comp (0 : 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] Θ.ExtendedLevel k) + (fderiv ℝ (T.kernelOperator t) x0).flip ζ0)
        (T.kernelOperator t x0)) (x0, ζ0) := by
    have e := funext (fieldEquation_augment_apply (T := T) (𝒢 := 𝒢) (σ := σ) (κ := κ) (ix := ix) (O₁ := O₁) t)
    rw [e]
    have hfst : HasFDerivAt (Prod.fst : 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k → 𝒮.configScale.CompletedLevel (k + 1))
        (ContinuousLinearMap.fst ℝ _ _) (x0, ζ0) := hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k → Θ.ExtendedLevel k)
        (ContinuousLinearMap.snd ℝ _ _) (x0, ζ0) := hasFDerivAt_snd
    have h1 := (dF x0).hasFDerivAt.comp (f := Prod.fst) (x0, ζ0) hfst
    have h2 := ((dev x0).hasFDerivAt.comp (f := Prod.fst) (x0, ζ0) hfst).clm_apply
      hsnd
    have h3 := (dσ x0).hasFDerivAt.comp (f := Prod.fst) (x0, ζ0) hfst
    have h4 := (dκ x0).hasFDerivAt.comp (f := Prod.fst) (x0, ζ0) hfst
    have h5 := (Θ.constraintProjection k ix).hasFDerivAt.comp (f := Prod.snd) (x0, ζ0) hsnd
    have h6 := ((dP x0).hasFDerivAt.comp (f := Prod.fst) (x0, ζ0) hfst).clm_apply
      hsnd
    refine (((h1.sub (h2.sub h3)).prodMk (h4.sub h5)).prodMk h6).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => ?_
    simp [linearization] <;> (try abel_nf) <;> (try simp)
  rw [hΦ.fderiv]
  refine surjective_linearization_of_dense_subset_range _ _ _ _ _ _ _ (𝒢.gaugeFixing t x0) (sf.1 t x0).1 (stf.2.2.2.1 t x0).1 hb
    (stf.2.2.2.2.1 t x0 ζ0).1 hd
    (Set.range (Prod.map (Prod.map (𝒮.equationScale.toCompletedLevel k) (id : RealCoordinateSpace q → RealCoordinateSpace q)) (Θ.targetScale.toCompletedLevel k)))
    (((denseRange_toCompletedLevel 𝒮.equationScale k).prodMap denseRange_id).prodMap (denseRange_toCompletedLevel Θ.targetScale k)) ?_
  rintro _ ⟨⟨⟨y, c0⟩, h⟩, rfl⟩
  obtain ⟨v, η, y', h', c', hy', hh', hc', e1, e2, e3⟩ := htr y h c0
  refine ⟨(𝒮.configScale.toCompletedLevel (k + 1) v, Θ.toExtendedLevel k η), ?_⟩
  have ha : fderiv ℝ (𝒢.fieldEquation t) x0 (𝒮.configScale.toCompletedLevel (k + 1) v) = 𝒮.equationScale.toCompletedLevel k (𝒮.linearizedEquation t u v) := by
    show 𝒢.linearizedEquation t x0 (𝒮.configScale.toCompletedLevel (k + 1) v) = _
    rw [hx0, (sv.2.2.2.2 t u).2.2.2.2.2.1]
    exact continuousExtension_toCompletedLevel (sv.2.2.2.2 t u).2.2.1 v
  have hbv := fderiv_toCompletedLevel_of_hasDirectionalDeriv 𝒮.configScale 𝒮.equationScale h𝒮.equation_isAdmissible hbs (g := fun w => Θ.perturbation t w ξ - σ t w)
    (fun w => by simp only [Pi.sub_apply]; rw [((stv t w).1 ξ).2.1, completedPerturbation_toCompletedLevel h𝒮 hk hR hok, map_sub]) hy'
  have hcv := fderiv_toCompletedLevel_of_hasDerivAt 𝒮.configScale (dκ x0).hasFDerivAt (g := κ t) (fun w => smoothExtensionInto_toCompletedLevel h𝒮 hk hok t w) hc'
  have hdv := fderiv_toCompletedLevel_of_hasDirectionalDeriv 𝒮.configScale Θ.targetScale hΘ.targetScale_isAdmissible hd1 (g := fun w => Θ.kernelOperator t w ξ) (fun w => ((stv t w).1 ξ).1) hh'
  have hB : T.perturbation t x0 (Θ.toExtendedLevel k η) = 𝒮.equationScale.toCompletedLevel k (Θ.perturbation t u η) := ((stv t u).1 η).2.1
  have hP0 : T.kernelOperator t x0 (Θ.toExtendedLevel k η) = Θ.targetScale.toCompletedLevel k (Θ.kernelOperator t u η) := ((stv t u).1 η).1
  rw [ContinuousLinearMap.coe_coe, linearization_apply, Prod.map_apply, Prod.map_apply, id, ha, hbv, hB, hcv, hdv, hP0, ← e1, ← e2]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [map_sub]
  · ext j
    simp only [PiLp.sub_apply, constraintProjection_toExtendedLevel]
    exact e3 j
  · simp only [map_add]

end
end AugmentedLinearizationSurjectivity
end MonopoleEquations
