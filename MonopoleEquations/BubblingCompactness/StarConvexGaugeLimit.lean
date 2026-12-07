import MonopoleEquations.BubblingCompactness.StarConvexFrameConvergence
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open LocalDataLimit

theorem starConvexGaugeLimitExists_holds [Fact RadialGaugeExists] [Fact RadialGaugeBound] [Fact GaugeInvarianceProperties] [Fact CovariantCoordinateBounds]
    [Fact SmoothLocalCompactness] [Fact UniformContDiffBoundClosure] [Fact EquationsPassToSmoothLimit] : StarConvexGaugeLimitExists := by
  intro r s V _ _ _ P τ hP ι l D U q e' he' hst hok hse hjet
  have hUo : IsOpen U := he'.isOpen
  have hGL := (Fact.out : GaugeInvarianceProperties) r s V P τ hP
  let Un : ι → Set RealFourSpace := fun n => visibleSet q (smoothLocus (D n) U)
  have hrestrSmooth : ∀ n, ((D n).restrict (Un n)).IsSmooth := fun n =>
    isSmooth_restrict_of_subset_smoothLocus (D n) U (Un n) (isOpen_visibleSet q (isOpen_smoothLocus _ _)) (visibleSet_subset _ _)
  have hex : ∀ n, ∃ g : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn g (Un n) ∧
      IsRadialGauge (D n).frame (gaugeTransform (D n).frame g (D n).potential) q (Un n) := fun n =>
    (Fact.out : RadialGaugeExists) r s (D n).frame (Un n) q (D n).potential (hrestrSmooth n).frame_isSmoothOn (starConvex_visibleSet _ _) (hrestrSmooth n).potential_contDiffOn
  choose g hgU hgR using hex
  have hco := tendstoSmoothLocally_coframe P τ hP he' hse
  have hloc : ∀ x ∈ U, ∃ ρ > 0, (∀ᶠ n in (l : Filter ι), ball x ρ ⊆ Un n) ∧ ∀ k,
      UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k (fun n => ((D n).applyGaugeTransform P (g n)).potential) ∧
      UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k (fun n => ((D n).applyGaugeTransform P (g n)).spinor) := by
    intro x hx
    obtain ⟨ρ, hρ, W, K, R, hWo, hWst, hqW, hWcv, hxW, hWK, hK, hKU, hWR⟩ := exists_convex_nhds_segment_of_starConvex hUo hst hx
    have hKO := eventually_subset_smoothLocus hUo hok hK hKU
    have hWU : ∀ᶠ n in (l : Filter ι), W ⊆ Un n := by
      filter_upwards [hKO] with n hn y hy
      exact (hWcv.segment_subset hqW hy).trans (hWK.trans hn)
    have hF : UniformlyBoundedFrames (l : Filter ι) (fun _ => W) (fun n => (D n).frame) :=
      uniformlyBoundedFrames_of_tendstoSmoothLocally hse hco hWK hK hKU (hWU.mono fun n hn => (isSmooth_restrict_of_subset (D n) (hrestrSmooth n) hWo hn).frame_isSmoothOn)
    have hJ : ∀ d, ∃ t, ∀ᶠ n in (l : Filter ι), ∀ y ∈ W, ((D n).applyGaugeTransform P (g n)).FieldJetBound P d y t := by
      intro d
      obtain ⟨t, ht⟩ := exists_eventually_fieldJetBound P hjet hK hKU d
      refine ⟨t, ?_⟩
      filter_upwards [ht, hWU] with n hn hw y hy
      exact fieldJetBound_gaugeTransform_of_restrict P (D n) (Un n) (g n)
        ((((hGL ((D n).restrict (Un n)) (g n) (hrestrSmooth n) (hgU n)).2 y (hw hy)).2.1 d t).2
          ((fieldJetBound_restrict_iff P (D n) (Un n)).2 (hn y (hWK hy))))
    have hA : ∀ k, UniformContDiffBound (l : Filter ι) (fun _ => W) k (fun n => ((D n).applyGaugeTransform P (g n)).potential) := by
      refine (Fact.out : RadialGaugeBound) r s ι (l : Filter ι) (fun _ => W) (fun _ => q)
        (fun n => (D n).frame) (fun n => ((D n).applyGaugeTransform P (g n)).potential) R hF ?_ ?_
      · filter_upwards [hWU] with n hw
        exact ⟨hWst, hWR, ((hGL ((D n).restrict (Un n)) (g n) (hrestrSmooth n) (hgU n)).1.potential_contDiffOn).mono hw,
          fun y hy => hgR n y (hw hy)⟩
      · intro k
        obtain ⟨t, ht⟩ := hJ (k + 2)
        refine ⟨(1 + |t|) ^ (k + 2), ?_⟩
        filter_upwards [ht] with n hn I hI i j y hy
        exact ((hn y hy).fieldStrength_jetLe i j I (by omega)).trans (pow_le_one_add_abs_pow t (by omega))
    have hΦ : ∀ k, UniformContDiffBound (l : Filter ι) (fun _ => W) (k + 1)
        (fun n => ((D n).applyGaugeTransform P (g n)).spinor) := by
      intro k
      refine ((Fact.out : CovariantCoordinateBounds) ι V (l : Filter ι) (fun _ => W) (fun n => (D n).frame) hF).2.1 k
        (fun n => P.gaugeConnection ((D n).applyGaugeTransform P (g n)).potential) (fun n => ((D n).applyGaugeTransform P (g n)).spinor)
        (uniformContDiffBound_gaugeConnection P (l : Filter ι) _ _ k (hA k)) ?_
      obtain ⟨t, ht⟩ := hJ (k + 2)
      refine ⟨(1 + |t|) ^ (k + 2), ?_⟩
      filter_upwards [ht, hWU] with n hn hw
      refine ⟨((hGL ((D n).restrict (Un n)) (g n) (hrestrSmooth n) (hgU n)).1.spinor_contDiffOn).mono hw,
        fun I hI y hy => ?_⟩
      exact ((hn y hy).spinor_jetLe I (by omega)).trans (pow_le_one_add_abs_pow t (by omega))
    have hsub : ∀ᶠ n in (l : Filter ι), IsOpen ((fun _ => ball x ρ) n) ∧
        (fun _ => ball x ρ) n ⊆ (fun _ => W) n :=
      Eventually.of_forall fun _ => ⟨isOpen_ball, hxW⟩
    exact ⟨ρ, hρ, hWU.mono fun n hn => hxW.trans hn,
      fun k => ⟨(hA k).mono le_rfl hsub, (hΦ k).mono (by omega) hsub⟩⟩
  have hLA : LocallyUniformContDiffBounded (l : Filter ι) U (fun n => ((D n).applyGaugeTransform P (g n)).potential) := fun x hx k => by
    obtain ⟨ρ, hρ, -, h⟩ := hloc x hx
    exact ⟨ρ, hρ, (h k).1⟩
  have hLΦ : LocallyUniformContDiffBounded (l : Filter ι) U (fun n => ((D n).applyGaugeTransform P (g n)).spinor) := fun x hx k => by
    obtain ⟨ρ, hρ, -, h⟩ := hloc x hx
    exact ⟨ρ, hρ, (h k).2⟩
  obtain ⟨A', hA'⟩ := (Fact.out : SmoothLocalCompactness) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) l U _ hUo hLA
  obtain ⟨Φ', hΦ'⟩ := (Fact.out : SmoothLocalCompactness) ι RealFourSpace V l U _ hUo hLΦ
  refine ⟨g, A', Φ', ⟨he', hok, ?_, hse, hA', hΦ'⟩, ?_⟩
  · intro x hx
    obtain ⟨ρ, hρ, hb, -⟩ := hloc x hx
    exact ⟨ρ, hρ, hb.mono fun n hn =>
      ⟨(hgU n).contDiffOn.mono hn, fun y hy => (hgU n).mem_unitary y (hn hy)⟩⟩
  · intro x hx
    obtain ⟨ρ, hρ, hb, -⟩ := hloc x hx
    have hxn : ∀ᶠ n in (l : Filter ι), x ∈ Un n := hb.mono fun n hn => hn (mem_ball_self hρ)
    exact sum_smul_cotangentTensorMap_eq_zero_of_tendsto (hco.tendsto hx) (hA'.tendsto hx) (x - q) (hxn.mono fun n hn => hgR n x hn)

instance instFactStarConvexGaugeLimitExists
    [Fact RadialGaugeExists] [Fact RadialGaugeBound] [Fact GaugeInvarianceProperties] [Fact CovariantCoordinateBounds] [Fact SmoothLocalCompactness]
    [Fact UniformContDiffBoundClosure] [Fact EquationsPassToSmoothLimit] : Fact StarConvexGaugeLimitExists := ⟨starConvexGaugeLimitExists_holds⟩

end MonopoleEquations
