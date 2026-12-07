import MonopoleEquations.ProductDecompositionDegree.GaugeExponentialPointwise
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeExponential

theorem smoothSections_ext {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u v : κ.smoothSections)
    (h : 𝒜.EqOnTargets u.1 v.1) : u = v := by
  have hu := (show κ.IsSmoothSection u.1 ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u.1 a x = 0 from u.2).2
  have hv := (show κ.IsSmoothSection v.1 ∧ ∀ a x, x ∉ 𝒜.chartTarget a → v.1 a x = 0 from v.2).2
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a hx
  · rw [hu a x hx, hv a x hx]

theorem continuous_val_expMap {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
    {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {J : Set ℝ} {G : Type} [Group G]
    {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G}
    {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)} (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) : Continuous fun η => val (𝒢.expMap η) := by
  have h : (fun η => val (𝒢.expMap η)) = fun η => NormedSpace.exp (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (7 + 2) (7 + 2) (7 + 2)
      𝒮.mul (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (7 + 2) (7 + 2) 𝒮.infinitesimalEmbedding η)) (𝒮.algebraScale.toCompletedLevel (7 + 2) 𝒮.one) := funext fun η => hR.expMap_eq_exp η
  rw [h]
  have hexp : Continuous (NormedSpace.exp : (𝒮.algebraScale.CompletedLevel (7 + 2) →L[ℝ] 𝒮.algebraScale.CompletedLevel (7 + 2)) → _) :=
    continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  exact (hexp.comp ((𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (7 + 2) (7 + 2) (7 + 2) 𝒮.mul).continuous.comp
    (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (7 + 2) (7 + 2) 𝒮.infinitesimalEmbedding).continuous)).clm_apply continuous_const

theorem restrict_exp {r s s' : ℕ} (σ : Fin s' → Fin s) (g : GaugeAmbientAlgebra r s) :
    GaugeAmbientAlgebra.restrict σ (NormedSpace.exp g) = NormedSpace.exp (GaugeAmbientAlgebra.restrict σ g) := by
  let f : GaugeAmbientAlgebra r s →+* GaugeAmbientAlgebra r s' :=
    RingHom.prodMap (RingHom.id _) (RingHom.pi fun i => Pi.evalRingHom (fun _ : Fin s => ℂ) (σ i))
  have hf : Continuous f :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (σ i)).comp continuous_snd)
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f hf g
    ((NormedSpace.expSeries_radius_eq_top ℝ (GaugeAmbientAlgebra r s)).symm ▸ edist_lt_top _ _)

theorem tenMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (L : W →L[ℝ] W') (v : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap 1 L v i = L (v i) := by
  simp [pullbackTensorMap, PiLp.single_apply]

end GaugeExponential
end MonopoleEquations
