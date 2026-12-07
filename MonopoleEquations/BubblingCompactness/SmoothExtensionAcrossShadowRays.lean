import MonopoleEquations.BubblingCompactness.ShadowRayJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialLimitExtension
open SlitBallExtension
variable {ι : Type} {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exists_norm_iteratedFDeriv_le_off_shadowRays [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] [Fact RadialGaugeBound] [Fact CovariantCoordinateBounds] [Fact ShadowRaysGeometry]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {e' : Frame} {U S : Set RealFourSpace}
    {q : RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V} (hconv : Convex ℝ U) (hS : S.Finite) (hq : q ∈ U)
    (hqS : q ∉ S) (he' : e'.IsSmoothOn U) (hG : ConvergesAfterGauge P (l : Filter ι) D g ⟨U \ shadowRays q S, e', A, Φ⟩)
    (hrad : IsRadialGauge e' A q (U \ shadowRays q S))
    (hjl : EventuallyJetBoundedLocally P (l : Filter ι) D (U \ S)) (hpj : EventuallyJetBoundedPunctured P (l : Filter ι) D S) :
    ∀ x ∈ U, ∃ δ > 0, ∀ k, ∃ C, ∀ y ∈ ball x δ \ shadowRays q S,
      ‖iteratedFDeriv ℝ k A y‖ ≤ C ∧ ‖iteratedFDeriv ℝ k Φ y‖ ≤ C := by
  intro x hx
  have hU := he'.isOpen
  obtain ⟨δ, hδ, T, K, hTo, hTc, hqT, hxT, hTK, hK, hKU, R, hTR⟩ := exists_convex_tube_subset_compact_subset hU hq hx hconv
  have hRG := ((Fact.out : ShadowRaysGeometry) T S hTo hTc ⟨q, hqT⟩ hS).1 q
  have hZc : IsClosed (shadowRays q S) := hRG.1
  have hSZ : S ⊆ shadowRays q S := hRG.2.2.1
  have hstar : StarConvex ℝ q (T \ shadowRays q S) := hRG.2.2.2 hqT hqS
  have hWo : IsOpen (T \ shadowRays q S) := hTo.sdiff hZc
  have hWsub : T \ shadowRays q S ⊆ U \ shadowRays q S := fun y hy => ⟨hKU (hTK hy.1), hy.2⟩
  have hInv := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D g _ hG
  have hGW : ConvergesAfterGauge P (l : Filter ι) D g ⟨T \ shadowRays q S, e', A, Φ⟩ := hInv.2.2.1 _ hWsub hWo
  have hJ : ∀ d, ∃ t, ∀ y ∈ T \ shadowRays q S, ∀ᶠ n in (l : Filter ι), (D n).FieldJetBound P d y t := by
    intro d
    obtain ⟨t, ht⟩ := exists_fieldJetBound_of_isCompact P hjl hpj hK (hKU.trans subset_union_left) d
    exact ⟨t, fun y hy => ht y ⟨hTK hy.1, fun h => hy.2 (hSZ h)⟩⟩
  have hFUB : UniformlyBoundedFrames (⊤ : Filter Unit) (fun _ => T \ shadowRays q S) (fun _ => e') :=
    uniformlyBoundedFrames_of_subset_isCompact he' hK hKU (sdiff_subset.trans hTK) hWo
  have hjets := exists_jet_bound_of_convergesAfterGauge P τ hP hGW hJ
  have hAUB : ∀ k, UniformContDiffBound (⊤ : Filter Unit) (fun _ => T \ shadowRays q S) k (fun _ => A) := by
    refine (Fact.out : RadialGaugeBound) r s Unit ⊤ (fun _ => T \ shadowRays q S) (fun _ => q)
      (fun _ => e') (fun _ => A) R hFUB
      (eventually_top.2 fun _ => ⟨hstar, fun y hy => hTR hy.1, hGW.tendsto_potential.contDiffOn,
        fun y hy => hrad y (hWsub hy)⟩) (fun k => ?_)
    obtain ⟨C, hC⟩ := hjets k
    exact ⟨C, eventually_top.2 fun _ I hI i j y hy => (hC I hI y hy).1 i j⟩
  let L : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] (Fin 4 → (V →L[ℝ] V)) :=
    ContinuousLinearMap.pi fun i => P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i
  have hΓUB : ∀ k, UniformContDiffBound (⊤ : Filter Unit) (fun _ => T \ shadowRays q S) k (fun _ => P.gaugeConnection A) := fun k =>
    ((hAUB k).continuousLinearMap_comp L).congr_eventuallyEqOn (eventually_top.2 fun _ => fun x _ => funext fun i => rfl)
  have hΦUB : ∀ k, UniformContDiffBound (⊤ : Filter Unit) (fun _ => T \ shadowRays q S) k (fun _ => Φ) := by
    intro k
    have := ((Fact.out : CovariantCoordinateBounds) Unit V ⊤ (fun _ => T \ shadowRays q S) (fun _ => e')
      hFUB).2.1 k (fun _ => P.gaugeConnection A) (fun _ => Φ) (hΓUB k) ?_
    · exact this.mono (Nat.le_succ k) (eventually_top.2 fun _ => ⟨hWo, subset_rfl⟩)
    · obtain ⟨C, hC⟩ := hjets (k + 1)
      exact ⟨C, eventually_top.2 fun _ => ⟨hGW.tendsto_spinor.contDiffOn, fun I hI y hy => (hC I hI y hy).2⟩⟩
  refine ⟨δ, hδ, fun k => ?_⟩
  obtain ⟨C1, hC1⟩ := hAUB k
  obtain ⟨C2, hC2⟩ := hΦUB k
  obtain ⟨-, -, hb1⟩ := eventually_top.1 hC1 ()
  obtain ⟨-, -, hb2⟩ := eventually_top.1 hC2 ()
  refine ⟨max C1 C2, fun y hy => ?_⟩
  have hyW : y ∈ T \ shadowRays q S := ⟨hxT hy.1, hy.2⟩
  exact ⟨(hb1 k le_rfl y hyW).trans (le_max_left _ _), (hb2 k le_rfl y hyW).trans (le_max_right _ _)⟩

theorem exists_smooth_extension_across_shadowRays [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] [Fact RadialGaugeBound] [Fact CovariantCoordinateBounds] [Fact ShadowRaysGeometry]
    [Fact SmoothExtensionAcrossShadowRays] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {e' : Frame} {U S : Set RealFourSpace}
    {q : RealFourSpace} {A : GaugePotential r s} {Φ : RealFourSpace → V} (hconv : Convex ℝ U) (hS : S.Finite) (hq : q ∈ U)
    (hgen : IsGenericCenter q S) (he' : e'.IsSmoothOn U)
    (hG : ConvergesAfterGauge P (l : Filter ι) D g ⟨U \ shadowRays q S, e', A, Φ⟩)
    (hrad : IsRadialGauge e' A q (U \ shadowRays q S))
    (hjl : EventuallyJetBoundedLocally P (l : Filter ι) D (U \ S)) (hpj : EventuallyJetBoundedPunctured P (l : Filter ι) D S) :
    (∃ A' : GaugePotential r s, ContDiffOn ℝ ∞ A' U ∧ EqOn A' A (U \ shadowRays q S)) ∧
    (∃ Φ' : RealFourSpace → V, ContDiffOn ℝ ∞ Φ' U ∧ EqOn Φ' Φ (U \ shadowRays q S)) := by
  have hb := exists_norm_iteratedFDeriv_le_off_shadowRays P τ hP hconv hS hq hgen.1 he' hG hrad hjl hpj
  have hER := ((Fact.out : SmoothExtensionAcrossShadowRays) U S (shadowRays q S) he'.isOpen hS (Or.inr ⟨q, hgen, rfl⟩)).1
  refine ⟨hER _ A hG.tendsto_potential.contDiffOn (fun x hx => ?_), hER _ Φ hG.tendsto_spinor.contDiffOn (fun x hx => ?_)⟩
  · obtain ⟨δ, hδ, h⟩ := hb x hx
    exact ⟨δ, hδ, fun k => ⟨(h k).choose, fun y hy => ((h k).choose_spec y hy).1⟩⟩
  · obtain ⟨δ, hδ, h⟩ := hb x hx
    exact ⟨δ, hδ, fun k => ⟨(h k).choose, fun y hy => ((h k).choose_spec y hy).2⟩⟩

end RadialLimitExtension
end MonopoleEquations
