import MonopoleEquations.ThickenedFiniteIndexSystems.ThickenedZeroSetRegionLifts
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedLevelInjectivity
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem extension_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem toCompletedLevel_injective [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1

end CompletedLevelInjectivity
open CompletedLevelInjectivity ThickeningData

theorem framedChartsHaveSmoothLifts_holds [Fact ThickenedZeroSetDescription] [Fact HasSmoothLocalGaugeFixing] [Fact ExtendedThickeningZerosSmooth] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData]
    [Fact OrthonormalFrameProperties] [Fact ThickeningIsAdmissible] [Fact ContinuousExtensionProperties] : FramedChartsHaveSmoothLifts := by
  unfold FramedChartsHaveSmoothLifts
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 h𝒮 k hk J G _ 𝒢 val hR q σ κ hext SW SP _ _ _ _ N Θ hΘ
    O₀ O₁ ε r T hT ix hJ hO₀ hO₁ hO hε hG 𝒢' T' t₀ c ξ₀ hRg
  obtain ⟨hV', -, hTV, hiff, -, -, -, hfr⟩ := (Fact.out : ThickenedZeroSetDescription) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
    q σ κ hext SW SP N Θ hΘ O₀ O₁ ε r T hT ix hJ hO₀ hO₁ hO hε hG
  have hPre : 𝒢.SatisfiesGlobalAxioms := (Fact.out : LevelCompletionGlobalAxioms) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  have hz₀ := (hiff t₀ c ξ₀).2 hRg
  have hO : (t₀, 𝒮.configScale.toCompletedLevel (k + 1) c) ∈ T'.domain := hz₀.1.1
  have hinv : (𝒢.gaugeFixing t₀ (𝒮.configScale.toCompletedLevel (k + 1) c) ∘L 𝒢.infinitesimalAction t₀ (𝒮.configScale.toCompletedLevel (k + 1) c)).IsInvertible :=
    hV'.isInvertible_gaugeFixing_comp_infinitesimalAction _ _ (hTV.domain_subset hO)
  obtain ⟨Nc, ξc, hNo, hz0N, hξs, -, hsl⟩ :=
    (Fact.out : HasSmoothLocalGaugeFixing) _ _ _ _ _ 𝒢 hPre (t₀, 𝒮.configScale.toCompletedLevel (k + 1) c) hinv
  refine ⟨{w | (w.1, w.2.1) ∈ Nc}, (hNo.preimage (by fun_prop)).mem_nhds hz0N, ?_⟩
  intro n V ψ fr hch
  have hEV := (Fact.out : ThickeningIsAdmissible) _ _ _ _ _ 𝒢' hV' _ _ T' r hTV
  have hFE := (Fact.out : OrthonormalFrameProperties) _ _ _ _ _ 𝒢' hV' _ _ T' r hTV
  have hSV := (Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR
  set g : ℝ × RealCoordinateSpace n → G := fun v => 𝒢.expMap (ξc (v.1, (ψ v).1)) with hg
  have hmemV : ∀ v ∈ V, (v.1, (ψ v).1) ∈ Nc := fun v hv => (hch.mem_slice v hv).1
  have hZ : ∀ v ∈ V, (v.1, (T'.toGaugeSystem 𝒢').action v.1 (g v) (ψ v)) ∈ (T'.toGaugeSystem 𝒢').zeroSet := by
    intro v hv
    have h1 := hch.isLiftedChart.mem_zeroSet v hv
    refine ⟨hEV.1.act_mem_domain _ _ _ h1.1, ?_⟩
    have := hEV.1.equation_act _ _ (g v) h1.1
    show (T'.toGaugeSystem 𝒢').fieldEquation v.1 ((T'.toGaugeSystem 𝒢').action v.1 (g v) (ψ v)) = 0
    rw [this, h1.2, map_zero]
  have hδ : ∀ v ∈ V, 𝒢.gaugeFixing v.1 (𝒮.configScale.toCompletedLevel (k + 1) c) (((T'.toGaugeSystem 𝒢').action v.1 (g v) (ψ v)).1 -
      𝒮.configScale.toCompletedLevel (k + 1) c) = 0 := fun v hv => hsl _ (hmemV v hv)
  have key : ∀ v ∈ V, ∃ (u : SX) (ξ : SW × RealCoordinateSpace N × RealCoordinateSpace N) (χ : Fin r → SW × RealCoordinateSpace N × RealCoordinateSpace N),
      𝒮.configScale.toCompletedLevel (k + 1) u = ((T'.toGaugeSystem 𝒢').action v.1 (g v) (ψ v)).1 ∧
      Θ.toExtendedLevel k ξ = ((T'.toGaugeSystem 𝒢').action v.1 (g v) (ψ v)).2 ∧
      (∀ a, Θ.toExtendedLevel k (χ a) = T'.extensionAction (g v) (fr v (EuclideanSpace.single a 1))) ∧ Θ.IsOrthonormalKernelFrame v.1 u χ := by
    intro v hv
    obtain ⟨u, ξ, hu, hξ⟩ := ((Fact.out : ExtendedThickeningZerosSmooth) SX SY SL SA ST 𝒮 h𝒮 k hk J G 𝒢 val hR q σ κ hext
      SW SP N Θ hΘ O₀ O₁ ε r T hT ix v.1 _ _ (hZ v hv).2).1 c (hδ v hv)
    have hO' : (v.1, (ψ v).1) ∈ T'.domain := (hch.isLiftedChart.mem_zeroSet v hv).1.1
    have hfrm := ((hFE.2.1 v.1 (ψ v).1 (fr v) hO' (hch.isOrthonormalKernelFrame v hv)).2.2.2.1 (g v)).1
    have hfrm' : T'.IsOrthonormalKernelFrame v.1 (𝒮.configScale.toCompletedLevel (k + 1) u) ((T'.extensionAction (g v) : Θ.ExtendedLevel k →L[ℝ] Θ.ExtendedLevel k) ∘L fr v) := by
      rw [hu]; exact hfrm
    obtain ⟨χ, hχ1, hχ2⟩ := hfr v.1 u _ hfrm'
    exact ⟨u, ξ, χ, hu, hξ, fun a => by rw [hχ1]; rfl, hχ2⟩
  choose! u ξ χ hu hξ hχ hχF using key
  refine ⟨g, u, ξ, χ, fun v hv => ⟨?_, fun a => (hχ v hv a).symm, ?_, hχF v hv, ?_⟩, ?_⟩
  · exact Prod.ext (hu v hv).symm (hξ v hv).symm
  · apply (hiff _ _ _).1
    have e : (T'.toGaugeSystem 𝒢').action v.1 (g v) (ψ v) = (𝒮.configScale.toCompletedLevel (k + 1) (u v), Θ.toExtendedLevel k (ξ v)) :=
      Prod.ext (hu v hv).symm (hξ v hv).symm
    have := hZ v hv
    rwa [e] at this
  · have h1 := hδ v hv
    rw [← hu v hv, ← map_sub, (hSV.2.2.2.2 v.1 c).2.2.2.2.2.2,
      extension_toCompletedLevel _ _ (hSV.2.2.2.2 v.1 c).2.2.2.1] at h1
    exact toCompletedLevel_injective _ _ (h1.trans (map_zero _).symm)
  · have hc : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace n => (v.1, (ψ v).1)) V :=
      contDiffOn_fst.prodMk (contDiff_fst.comp_contDiffOn hch.isLiftedChart.contDiffOn)
    have hξc : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace n => ξc (v.1, (ψ v).1)) V :=
      hξs.comp hc (fun v hv => hmemV v hv)
    have h1 : ContDiffOn ℝ ∞ (fun v => ((T'.toGaugeSystem 𝒢').action v.1 (g v) (ψ v)).1) V :=
      hPre.contDiff_action_expMap.comp_contDiffOn (hξc.prodMk hc)
    have hA : ContDiffOn ℝ ∞ (fun v => (T'.extensionAction (g v) : Θ.ExtendedLevel k →L[ℝ] Θ.ExtendedLevel k)) V :=
      hTV.contDiff_extensionAction_expMap.comp_contDiffOn hξc
    have h2 : ContDiffOn ℝ ∞ (fun v => ((T'.toGaugeSystem 𝒢').action v.1 (g v) (ψ v)).2) V :=
      hA.clm_apply (contDiff_snd.comp_contDiffOn hch.isLiftedChart.contDiffOn)
    have h3 : ContDiffOn ℝ ∞ (fun v (a : Fin r) =>
        (T'.extensionAction (g v) : Θ.ExtendedLevel k →L[ℝ] Θ.ExtendedLevel k) (fr v (EuclideanSpace.single a 1))) V :=
      contDiffOn_pi.2 fun a => hA.clm_apply (hch.contDiffOn_frame.clm_apply contDiffOn_const)
    refine (h1.prodMk (h2.prodMk h3)).congr fun v hv => ?_
    rw [hu v hv, hξ v hv]
    refine Prod.ext rfl (Prod.ext rfl (funext fun a => ?_))
    exact hχ v hv a

instance instFactThickeningZerosRegular
    [Fact ThickenedZeroSetDescription] [Fact HasSmoothLocalGaugeFixing] [Fact ExtendedThickeningZerosSmooth] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData]
    [Fact OrthonormalFrameProperties] [Fact ThickeningIsAdmissible] [Fact ContinuousExtensionProperties] : Fact FramedChartsHaveSmoothLifts := ⟨framedChartsHaveSmoothLifts_holds⟩
end MonopoleEquations
