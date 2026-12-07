import MonopoleEquations.ProductDecompositionDegree.InfinitesimalActionAdjointBasic
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalActionAdjoint

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
theorem extend_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P)
    (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u
theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := (hE S σ S σ k k).2.2.1
theorem injective_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) := (hE S σ S σ k k).2.2.2.1
end

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]

theorem dualPairing_eq_inner_of_smooth (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (h𝒮 : 𝒮.IsAdmissible) (J : Set ℝ) {G : Type}
    [Group G] (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G)
    (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ)
    (pr : 𝒮.infinitesimalScale.CompletedLevel 7 →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel (7 + 2) →L[ℝ] ℝ) (ip : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] ℝ)
    (hs : ∀ w v ζ, pr (𝒮.infinitesimalScale.toCompletedLevel 7 (𝒮.sliceOperator t w v)) (𝒮.infinitesimalScale.toCompletedLevel (7 + 2) ζ) =
      ip (𝒮.configScale.toCompletedLevel (7 + 1) v) (𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.infinitesimalAction t w ζ))) :
    ∀ y u ξ, pr (𝒢.gaugeFixing t y u) ξ = ip u (𝒢.infinitesimalAction t y ξ) := by
  have hv := hV SX SY SL SA ST 𝒮 h𝒮 7 le_rfl J G 𝒢 val hR
  have hd := hv.2.2.1
  have hsm := hv.2.2.2.2
  let f : SX × SX × SL → 𝒮.configScale.CompletedLevel (7 + 1) × 𝒮.configScale.CompletedLevel (7 + 1) × 𝒮.infinitesimalScale.CompletedLevel (7 + 2) :=
    fun q => (𝒮.configScale.toCompletedLevel (7 + 1) q.1, 𝒮.configScale.toCompletedLevel (7 + 1) q.2.1, 𝒮.infinitesimalScale.toCompletedLevel (7 + 2) q.2.2)
  have hf : DenseRange f :=
    (denseRange_toCompletedLevel hE _ _).prodMap ((denseRange_toCompletedLevel hE _ _).prodMap (denseRange_toCompletedLevel hE _ _))
  let g1 : 𝒮.configScale.CompletedLevel (7 + 1) × 𝒮.configScale.CompletedLevel (7 + 1) × 𝒮.infinitesimalScale.CompletedLevel (7 + 2) → ℝ := fun p => pr (𝒢.gaugeFixing t p.1 p.2.1) p.2.2
  let g2 : 𝒮.configScale.CompletedLevel (7 + 1) × 𝒮.configScale.CompletedLevel (7 + 1) × 𝒮.infinitesimalScale.CompletedLevel (7 + 2) → ℝ := fun p => ip p.2.1 (𝒢.infinitesimalAction t p.1 p.2.2)
  have hg1 : Continuous g1 := by
    have : g1 = fun p => pr ((𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (7 + 1) 7 (𝒮.sliceBaseOperator t) +
        𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.infinitesimalScale (7 + 1) (7 + 1) 7 𝒮.sliceCorrection p.1) p.2.1) p.2.2 := by
      funext p; simp only [g1, hR.gaugeFixing_eq]
    rw [this]; fun_prop
  have hg2 : Continuous g2 := by
    have : g2 = fun p => ip p.2.1 (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep
      (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (7 + 2) (7 + 2) 𝒮.infinitesimalEmbedding p.2.2) p.1 + 𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (7 + 2) (7 + 1) (𝒮.infinitesimalAction t 0) p.2.2) := by
      funext p; simp only [g2, hd]
    rw [this]; fun_prop
  have heq : g1 = g2 := by
    refine hf.equalizer hg1 hg2 (funext fun q => ?_)
    obtain ⟨w, v, ζ⟩ := q
    have h := hsm t w
    simp only [Function.comp, f, g1, g2, h.2.2.2.2.2.2, h.2.2.2.2.1]
    rw [extend_toCompletedLevel hE _ _ _ _ _ h.2.2.2.1, extend_toCompletedLevel hE _ _ _ _ _ h.2.1]
    exact hs w v ζ
  intro y u ξ
  exact congrFun heq (y, u, ξ)
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem integral_inner_delta_eq_neg_integral_inner_infinitesimalAction (hF : DeformationOperatorSplitting) (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : B.ScaledSystem)
    (hg : 𝒟.IsGeometric 𝒮) (t : ℝ) (w v : B.configCocycle.smoothSections) (ζ : B.adjointCocycle.smoothSections) :
    (𝒟.metric t).frameGeometry.integral (fun a x => ⟪(𝒮.sliceOperator t w v).1 a x, ζ.1 a x⟫) =
      -(𝒟.metric t).frameGeometry.integral (fun a x => ⟪v.1 a x, (𝒮.infinitesimalAction t w ζ).1 a x⟫) := by
  obtain ⟨-, T, Ts, pL, pY, iL, iY, -, -, hadj, -, hpLT, -, hTsiL, -, -, -, -, -, hpt, -, hiL, -⟩ :=
    hF X 𝒜 r s V P hP B 𝒟 𝒮 hg t w
  have e1 := hadj v (iL ζ)
  have hl : (𝒟.metric t).frameGeometry.integral (fun a x => ⟪(T v).1 a x, (iL ζ).1 a x⟫) =
      (𝒟.metric t).frameGeometry.integral (fun a x => ⟪(𝒮.sliceOperator t w v).1 a x, ζ.1 a x⟫) := by
    refine InfinitesimalActionAdjoint.integral_congr _ fun a x hx => ?_
    have h1 := hpt (iL ζ) a x hx
    rw [(hiL ζ).1, (hiL ζ).2] at h1
    have h2 := hpt (T v) a x hx
    have h3 : (pL (T v)).1 a x = (𝒮.sliceOperator t w v).1 a x := by rw [← hpLT]; rfl
    rw [← h3, h2.1, h1.1]
    have hz := congrArg WithLp.ofLp h1.2
    have hs : ((iL ζ).1 a x).fst.snd = 0 ∧ ((iL ζ).1 a x).snd = 0 := by
      simp [Prod.ext_iff] at hz
      exact ⟨hz.1.symm, hz.2.symm⟩
    simp [WithLp.prod_inner_apply, hs.1, hs.2]
  have hr : (𝒟.metric t).frameGeometry.integral (fun a x => ⟪v.1 a x, (Ts (iL ζ)).1 a x⟫) =
      -(𝒟.metric t).frameGeometry.integral (fun a x => ⟪v.1 a x, (𝒮.infinitesimalAction t w ζ).1 a x⟫) := by
    rw [← InfinitesimalActionAdjoint.familyIntegral_neg]
    refine InfinitesimalActionAdjoint.integral_congr _ fun a x hx => ?_
    have : Ts (iL ζ) = -𝒮.infinitesimalAction t w ζ := by
      rw [← LinearMap.comp_apply, hTsiL]; rfl
    rw [this]; simp
  rw [← hl, e1, hr]
end
end InfinitesimalActionAdjoint
end MonopoleEquations
