import MonopoleEquations.NeckSplicingLimits.InnerProductSmoothConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeInnerProductLimit

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B}
  {p : ThickeningChoice 𝒜 r s V} {ι : Type} {l : Ultrafilter ι} {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {T : BubbleTree B p.numWords k}
  {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {zv : Fin T.numVertices → ι → RealFourSpace}
  {lam : Fin T.numVertices → ι → ℝ} {gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s} {κ : ℝ}

def vertexChartDensity (𝒟 : DeformationPath B) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (T : BubbleTree B p.numWords k) (ξ ξ₂ : ι → ThickenedTargetSpace 𝒜 V p.numWords) :
    Fin T.numVertices → ι → RealFourSpace → ℝ :=
  fun v n x => ⟪(ξ n).1 (T.chartIndex v) x, (ξ₂ n).1 (T.chartIndex v) x⟫ * ((𝒟.metric (z n).time).frame (T.chartIndex v)).volumeDensity x

def vertexProfileDensity (𝒟 : DeformationPath B) (T : BubbleTree B p.numWords k) (ψ ψ₂ : Fin T.numVertices → RealFourSpace → V) : Fin T.numVertices → RealFourSpace → ℝ :=
  fun v y => ⟪ψ v y, ψ₂ v y⟫ * ((𝒟.metric T.configuration.time).frame (T.chartIndex v)).volumeDensity (T.chartBasePoint v)

section
variable (hSet : StandingHypotheses 𝒟) (hT : LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ)
  {ξ ξ₂ : ι → ThickenedTargetSpace 𝒜 V p.numWords} {ξ' ξ₂' : ThickenedTargetSpace 𝒜 V p.numWords} {ψ ψ₂ : Fin T.numVertices → RealFourSpace → V}
  (h1 : IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv ξ ξ' ψ)
  (h2 : IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv ξ₂ ξ₂' ψ₂)
include hSet hT h1 h2

theorem eventually_isContinuous_inner [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] :
    ∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous fun a x => ⟪(ξ n).1 a x, (ξ₂ n).1 a x⟫ := by
  have hBA : HasAssociatedBundleCocycles := (‹Fact HasAssociatedBundleCocycles›).out
  have hCA : HasSmoothSectionCalculus := (‹Fact HasSmoothSectionCalculus›).out
  have hB0 : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := hBA (TransitionCocycle.trivial 𝒜 ℝ) hSet.isAdmissible
  filter_upwards [h1.isBoundedChiralAdjointFamily, h2.isBoundedChiralAdjointFamily] with n hn hn2
  exact (hCA (𝒟.metric T.configuration.time).frameGeometry B.negativeActionCocycle B.negativeActionCocycle).isSmooth_inner hB0.negativeActionCocycle_isOrthogonalCocycle hn.1.1.1 hn2.1.1.1 |>.1

theorem tendstoSmoothLocally_vertexChartDensity_rescaled [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics] (v : Fin T.numVertices) :
    TendstoSmoothLocally (l : Filter ι) (T.childAttachPoints v)ᶜ
      (fun n y => lam v n ^ 4 * vertexChartDensity 𝒟 z T ξ ξ₂ v n (affineRescale (zv v n) (lam v n) (T.rescalingLinearSeq 𝒟 z zv v n) y))
      (vertexProfileDensity 𝒟 T ψ ψ₂ v) := by
  obtain ⟨hAT, hE, hV, -, -⟩ := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv
    hT.bubbleTreeConvergence
  have hin := tendstoSmoothLocally_bilinear (h1.tendstoBubbleProfiles v) (h2.tendstoBubbleProfiles v) (innerSL ℝ (E := V))
  have hopen : IsOpen (T.childAttachPoints v)ᶜ := (hV v).1.isClosed.isOpen_compl
  have hvol := tendstoSmoothLocally_mono (tendstoSmoothLocally_volumeDensity_comp_rescalingMap (e := frameSeq 𝒟 z (T.chartIndex v)) (hE (T.chartIndex v)) ((𝒟.metric T.configuration.time).frame_isSmoothOn (T.chartIndex v))
    (hV v).2.1 (hAT.shrinkingAffineChart v)) (subset_univ _) hopen
  have hm := tendstoSmoothLocally_bilinear hin hvol (ContinuousLinearMap.mul ℝ ℝ)
  refine tendstoSmoothLocally_congr hm (fun y _ => rfl) fun x hx => ?_
  obtain ⟨ρ, hρ, hev⟩ := (hT.bubbleTreeConvergence.tendstoRescaledPotentialAwayFrom v).eventuallyUnitaryLocally_gauge x hx
  refine ⟨ρ, hρ, hev.mono fun n hn y hy => ?_⟩
  have key := inner_smul_groupAction_quaternionMul P hSet.isAdmissible (hn.mem_unitary y hy) (hT.bubbleTreeConvergence.isBlowUpSequenceAt v).norm_rotation_eq_one.2 (lam v n ^ 2)
    ((ξ n).1 (T.chartIndex v) (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y))
    ((ξ₂ n).1 (T.chartIndex v) (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y))
  refine Eq.trans ?_ (congrArg (fun t => t * (frameSeq 𝒟 z (T.chartIndex v) n).volumeDensity
    (rescalingMap (frameSeq 𝒟 z (T.chartIndex v) n) (zv v n) (lam v n) (T.spinFrame v) y)) key.symm)
  show lam v n ^ 4 *
    (⟪(ξ n).1 (T.chartIndex v) (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y),
      (ξ₂ n).1 (T.chartIndex v) (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y)⟫ *
      ((𝒟.metric (z n).time).frame (T.chartIndex v)).volumeDensity (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y)) = _
  ring

theorem eventually_parentScale_pos_and_le_one [Fact BubbleTreeCombinatorics] (v : Fin T.numVertices) :
    ∀ᶠ n in (l : Filter ι), 0 < parentScale T.parent lam v n ∧ parentScale T.parent lam v n ≤ 1 := by
  obtain ⟨hAT, -, -, -, -⟩ := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv
    hT.bubbleTreeConvergence
  cases h : T.parent v with
  | none => exact Eventually.of_forall fun n => by simp [parentScale, h]
  | some u =>
    filter_upwards [(hAT.shrinkingAffineChart u).tendsto_scale_zero.eventually (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))] with n hn
    simp only [parentScale, h, Option.elim]
    exact ⟨(hAT.shrinkingAffineChart u).scale_pos n, le_of_lt hn⟩

theorem forestDensityProfiles_vertexChartDensity [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics] [Fact CokernelFamilyNeckBound] [Fact NeckEstimates] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] :
    ForestDensityProfiles (l : Filter ι) T.parent T.attachingPoint T.chartBasePoint zv lam (T.rescalingLinearSeq 𝒟 z zv) (vertexChartDensity 𝒟 z T ξ ξ₂) (vertexProfileDensity 𝒟 T ψ ψ₂) := by
  obtain ⟨hAT, hE, hV, -, -⟩ := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv
    hT.bubbleTreeConvergence
  have hCF := eventually_isContinuous_inner hSet hT h1 h2
  have hVB : ∀ v, ∃ τ > 0, closedBall (T.chartBasePoint v) τ ⊆ 𝒜.chartTarget (T.chartIndex v) ∧ ∃ C, ∀ᶠ n in (l : Filter ι),
      ContinuousOn (fun x => ((𝒟.metric (z n).time).frame (T.chartIndex v)).volumeDensity x) (closedBall (T.chartBasePoint v) τ) ∧
      ∀ y ∈ closedBall (T.chartBasePoint v) τ, |((𝒟.metric (z n).time).frame (T.chartIndex v)).volumeDensity y| ≤ C := fun v =>
    exists_closedBall_eventually_abs_le (tendstoSmoothLocally_volumeDensity (e := frameSeq 𝒟 z (T.chartIndex v)) (hE (T.chartIndex v)) ((𝒟.metric T.configuration.time).frame_isSmoothOn (T.chartIndex v))) (hV v).2.1
  have hcont : ∀ v, ∃ τ > 0, ∃ C, ∀ᶠ n in (l : Filter ι), ContinuousOn (vertexChartDensity 𝒟 z T ξ ξ₂ v n) (ball (T.chartBasePoint v) τ) ∧
      ∀ y ∈ ball (T.chartBasePoint v) τ, |((𝒟.metric (z n).time).frame (T.chartIndex v)).volumeDensity y| ≤ C := by
    intro v
    obtain ⟨τ, hτ, hsub, C, hC⟩ := hVB v
    refine ⟨τ, hτ, C, ?_⟩
    filter_upwards [hC, hCF] with n hn hcf
    refine ⟨ContinuousOn.mul ((hcf.2 (T.chartIndex v)).mono (ball_subset_closedBall.trans hsub))
      (hn.1.mono ball_subset_closedBall), fun y hy => hn.2 y (ball_subset_closedBall hy)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v w h
    have hc := (hT.bubbleTreeConvergence.parent_lt_and_basePoint_eq v w h).2.2
    funext n x
    simp only [vertexChartDensity, hc]
  · intro v
    obtain ⟨τ, hτ, C, hC⟩ := hcont v
    exact ⟨τ, hτ, hC.mono fun n hn => hn.1⟩
  · intro v K hK hKc
    exact (tendstoUniformlyOn_and_eventually_contDiffOn (tendstoSmoothLocally_vertexChartDensity_rescaled hSet hT h1 h2 v) hK hKc).1
  · intro v
    exact (integrable_inner_of_integrable_norm_sq (h1.mem_chiralAdjointSolutionSet.2 v).1.continuous (h2.mem_chiralAdjointSolutionSet.2 v).1.continuous (h1.mem_chiralAdjointSolutionSet.2 v).2.2
      (h2.mem_chiralAdjointSolutionSet.2 v).2.2).mul_const _
  · intro v
    obtain ⟨τ, hτ, C, hC⟩ := hcont v
    have hk1 := (Fact.out : CokernelFamilyNeckBound) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hT ξ ξ' ψ h1 v
    have hk2 := (Fact.out : CokernelFamilyNeckBound) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hT ξ₂ ξ₂' ψ₂ h2 v
    have hpos : ∀ᶠ n in (l : Filter ι), 0 < lam v n ∧ 0 < parentScale T.parent lam v n :=
      (eventually_parentScale_pos_and_le_one hSet hT h1 h2 v).mono fun n hn => ⟨(hAT.shrinkingAffineChart v).scale_pos n, hn.1⟩
    refine ((Fact.out : NeckEstimates) ι l _ (zv v) (lam v) (parentScale T.parent lam v) hpos hk1).2.1
      (fun n x => ‖(ξ₂ n).1 (T.chartIndex v) x‖) (vertexChartDensity 𝒟 z T ξ ξ₂ v) (T.chartBasePoint v) C τ hτ hk2 (hAT.shrinkingAffineChart v).tendsto_center ?_
    filter_upwards [hC, eventually_parentScale_pos_and_le_one hSet hT h1 h2 v] with n hn hp
    refine ⟨hp.2, hn.1, fun x hx => ⟨norm_nonneg _, norm_nonneg _, ?_⟩⟩
    simp only [vertexChartDensity]
    rw [abs_mul]
    have ha := abs_real_inner_le_norm ((ξ n).1 (T.chartIndex v) x) ((ξ₂ n).1 (T.chartIndex v) x)
    have hv := hn.2 x hx
    have := mul_le_mul ha hv (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith

open Classical in
theorem massConcentratesAt_of_mem_atoms [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties] [Fact BubbleTreeCombinatorics] [Fact CokernelFamilyNeckBound] [Fact NeckEstimates] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] [Fact SubtreeMassConcentration] : ∀ q ∈ S, ∃ a, q ∈ (𝒜.chart a).source ∧ MassConcentratesAt (l : Filter ι)
      (fun n x => ⟪(ξ n).1 a x, (ξ₂ n).1 a x⟫ * ((𝒟.metric (z n).time).frame a).volumeDensity x) (fun _ => 𝒜.chart a q) (fun _ => 1)
      (∑ v, if T.basePoint v = q then ∫ y, ⟪ψ v y, ψ₂ v y⟫ else 0) := by
  intro q hq
  obtain ⟨hAT, -, hV, hBel, hRoot⟩ := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam
    gv hT.bubbleTreeConvergence
  obtain ⟨v₀, hv₀, hpt, hbel⟩ := hRoot q hq
  have hTB := ((Fact.out : SubtreeMassConcentration) ι (Fin T.numVertices) l T.parent T.attachingPoint T.chartBasePoint zv lam (T.rescalingLinearSeq 𝒟 z zv) (T.limitRescalingLinear 𝒟) hAT
    (vertexChartDensity 𝒟 z T ξ ξ₂) (vertexProfileDensity 𝒟 T ψ ψ₂) (forestDensityProfiles_vertexChartDensity hSet hT h1 h2) v₀).2 hv₀
  have hM : |(T.limitRescalingLinear 𝒟 v₀).det| * subtreeMass T.parent (fun w => ∫ y, vertexProfileDensity 𝒟 T ψ ψ₂ w y) v₀ =
      ∑ v, if T.basePoint v = q then ∫ y, ⟪ψ v y, ψ₂ v y⟫ else 0 := by
    unfold subtreeMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : IsDescendant T.parent w v₀
    · have hb := hBel w v₀ hw
      rw [if_pos hw, if_pos (hb.1.trans hpt)]
      simp only [vertexProfileDensity]
      rw [integral_mul_const]
      have hvol : ((𝒟.metric T.configuration.time).frame (T.chartIndex w)).volumeDensity (T.chartBasePoint w) = ((𝒟.metric T.configuration.time).frame (T.chartIndex v₀)).volumeDensity (T.chartBasePoint v₀) := by
        show ((𝒟.metric T.configuration.time).frame (T.chartIndex w)).volumeDensity (𝒜.chart (T.chartIndex w) (T.basePoint w)) =
          ((𝒟.metric T.configuration.time).frame (T.chartIndex v₀)).volumeDensity (𝒜.chart (T.chartIndex v₀) (T.basePoint v₀))
        rw [hb.1, hb.2]
      rw [hvol, mul_comm (∫ y, ⟪ψ w y, ψ₂ w y⟫), ← mul_assoc, (hV v₀).2.2, one_mul]
    · rw [if_neg hw, if_neg, mul_zero]
      intro hq'
      exact hw (hbel w hq')
  rw [hM] at hTB
  refine ⟨T.chartIndex v₀, hpt ▸ (hT.bubbleTreeConvergence.basePoint_mem_source v₀).1, ?_⟩
  have hbase : T.chartBasePoint v₀ = 𝒜.chart (T.chartIndex v₀) q := by
    show 𝒜.chart (T.chartIndex v₀) (T.basePoint v₀) = _
    rw [hpt]
  rw [hbase] at hTB
  exact hTB
end

open Classical in
theorem sum_atoms_sum_ite_eq_sum (hT : LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ) (I : Fin T.numVertices → ℝ) :
    ∑ q ∈ S, (∑ v, if T.basePoint v = q then I v else 0) = ∑ v, I v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq]
  rw [if_pos ((hT.bubbleTreeConvergence.mem_iff_exists_basePoint _).2 ⟨v, rfl⟩)]

end BubbleTreeInnerProductLimit
end MonopoleEquations
