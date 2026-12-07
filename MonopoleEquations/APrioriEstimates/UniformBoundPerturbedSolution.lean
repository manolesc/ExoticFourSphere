import MonopoleEquations.APrioriEstimates.PinnedSolutionNormBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

namespace PinnedSolutionSupremumBound
theorem isSmoothStructureFamily_const {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (S : ConformalStructureData B) (Ω : Set X) (h : S.Admissible Ω) : IsSmoothStructureFamily (fun _ : ℝ => S) := by
  refine ⟨fun a => ?_, h.contMDiff_conformalFactor.comp contMDiff_snd, h.contMDiff_cutoff.comp contMDiff_snd, h.contMDiff_depth.comp contMDiff_snd⟩
  exact (S.metric.frame_isSmoothOn a).contDiffOn.comp contDiffOn_snd fun z hz => hz.2
end PinnedSolutionSupremumBound

open PinnedSolutionSupremumBound in
theorem uniformBoundOfPerturbedSolution_holds [Fact SpinorNormBoundAtLocalMax] [Fact QuasiChartPullbackExists] [Fact PinnedPerturbationAdmissible] [Fact ChartBoundsImplyCurvatureBounds] [Fact ScalarsCurrentsChartIndependent] [Fact AtlasPropertiesHold] :
    UniformBoundOfPerturbedSolution := by
  intro δ₀ n hT C
  obtain ⟨K', hK'⟩ := (Fact.out : SpinorNormBoundAtLocalMax) C
  obtain ⟨C', hC'0, hC'⟩ := (Fact.out : ChartBoundsImplyCurvatureBounds) C
  set K0 : ℝ := max (max (‖firstRepBasePointAtOne‖ + 1) 10) K' with hK0
  set Kμ : ℝ := ∑ b : Fin 3, ‖InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap b‖ with hKμ
  have hK0p : 10 ≤ K0 := (le_max_right _ _).trans (le_max_left _ _)
  have hKμ0 : 0 ≤ Kμ := Finset.sum_nonneg fun b _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨K0 + Kμ * K0 ^ 2 + 6 * (C' + 1) + |C|, by positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω Y ζ R W ε v hA hε σ lam Xp c G hσ0 hσ1 hlam hlamΩ hXp hsol hnear hG
  have hadm : 𝒜.IsAdmissible := (‹Fact AtlasPropertiesHold›).out 𝒜
  have hok : S.Admissible Ω := hA.qualitative
  have hcfg : S.metric.IsSmoothConfiguration c := hsol.1
  have hcc := ((Fact.out : ScalarsCurrentsChartIndependent) δ₀ n hT X 𝒜 B S Ω hok).1 c hcfg
  set u : X → ℝ := 𝒜.globalize (fun a x => ‖c.matterField a x‖) with hu_def
  have hu : Continuous u := hadm.continuous_globalize hcc.2.1
  have hux : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u ((𝒜.chart a).symm x) = ‖c.matterField a x‖ :=
    fun a x hx => hadm.globalize_chart_symm hcc.2.1.1 a x hx
  have hmax : ∀ (q : X), (∃ p : X, ∀ q, u q ≤ u p) → u q ≤ K0 := by
    rintro q ⟨p, hp⟩
    refine (hp q).trans ?_
    by_cases hpG : p ∈ G
    · have hi := hadm.mem_chart_chartIndex_source p
      have hy := (𝒜.chart (𝒜.chartIndex p)).map_source hi
      have hl := (𝒜.chart (𝒜.chartIndex p)).left_inv hi
      have hyG : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTargetOver G (𝒜.chartIndex p) := ⟨hy, by simpa [hl] using hpG⟩
      have h1 := norm_le_of_distSeedOrbit_lt_one _ (hnear _ _ hyG)
      rw [← hux _ _ hy, hl] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
    obtain ⟨hpY, hpl⟩ := hG p hpG
    by_cases h10 : u p ≤ 10
    · exact h10.trans hK0p
    replace h10 := not_le.mp h10
    set O : Set X := interior {q | lam q = 1} ∩ {q | 10 < u q} with hO_def
    have hO : IsOpen O := isOpen_interior.inter (isOpen_lt continuous_const hu)
    have hpO : p ∈ O := ⟨mem_interior_iff_mem_nhds.mpr hpl, h10⟩
    have hOlam : ∀ q ∈ O, lam q = 1 := fun q hq => (interior_subset hq.1 : q ∈ {q | lam q = 1})
    have hXv : ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, ∀ᶠ y in 𝓝 x, Xp a y (c.matterField a y) = 0 := by
      intro a x hx
      filter_upwards [(hadm.isOpen_chartImage O hO a).mem_nhds hx] with y hy
      apply hXp.eq_zero_of_far a y hy.1
      left
      rw [← hux a y hy.1]
      exact hy.2.2.le
    have hsolO : S.IsPinnedSolutionOn n σ lam O c :=
      ((Fact.out : PinnedPerturbationAdmissible) δ₀ n hT X 𝒜 B (fun _ => S) Ω (fun _ => σ) (fun _ => lam)
        (isSmoothStructureFamily_const S Ω hok) (fun _ => hok) contDiff_const (hlam.comp contMDiff_snd)
        (fun _ => hlamΩ)).2.2.2.2 0 Xp c O hO hXv hsol
    obtain ⟨Q, hQbd, -⟩ := hA.exists_boundedChart p hpY
    obtain ⟨D, hDU, hframe, hDok, hsmu, hpull, hdict⟩ :=
      (Fact.out : QuasiChartPullbackExists) δ₀ n hT X 𝒜 B S Ω hok p Q c hcfg
    have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
    have hψc : ContinuousAt Q.map 0 := Q.continuousOn_map.continuousAt (isOpen_ball.mem_nhds h0)
    have hpre : Q.map ⁻¹' O ∈ 𝓝 (0 : RealFourSpace) :=
      hψc.preimage_mem_nhds (hO.mem_nhds (by rw [Q.map_zero]; exact hpO))
    obtain ⟨r0, hr0, hr0s⟩ := Metric.mem_nhds_iff.mp hpre
    have hr : 0 < min r0 1 := lt_min hr0 one_pos
    have hball : ball (0 : RealFourSpace) (min r0 1) ⊆ ball 0 1 ∩ Q.map ⁻¹' O := fun y hy =>
      ⟨ball_subset_ball (min_le_right _ _) hy, hr0s (ball_subset_ball (min_le_left _ _) hy)⟩
    have hP := hpull σ lam O (ball 0 (min r0 1)) isOpen_ball hball hlam hlamΩ hsolO
    have hP1 : (D.restrict (ball 0 (min r0 1))).IsPinnedSolution n (S.conformalFactor ∘ Q.map) (fun y => σ * S.cutoff (Q.map y))
        (fun _ => 1) := isPinnedSolution_one_of_eq_one hP fun y hy => hOlam _ (hball hy).2
    obtain ⟨hFr, hFf, hFρ⟩ := hQbd
    have hFρ' : IteratedFDerivBoundedOn (fun y => σ * S.cutoff (Q.map y)) (ball 0 1) 12 C :=
      iteratedFDerivBoundedOn_const_mul hFρ isOpen_ball (hsmu S.cutoff hok.contMDiff_cutoff) hσ0 hσ1
    have hD : ∀ x ∈ ball (0 : RealFourSpace) 1, ‖D.spinor x‖ = u (Q.map x) := by
      intro x hx
      have hb := hadm.mem_chart_chartIndex_source (Q.map x)
      have h := hdict x hx (𝒜.chartIndex (Q.map x)) hb
      dsimp only at h
      rw [h.1, ← hux _ _ ((𝒜.chart _).map_source hb), (𝒜.chart _).left_inv hb]
    have hloc : IsLocalMax (fun y => ‖D.spinor y‖) 0 := by
      filter_upwards [isOpen_ball.mem_nhds h0] with y hy
      rw [hD y hy, hD 0 h0, Q.map_zero]
      exact hp _
    have hFr' : FrameBoundedOn D.frame D.domain 12 C := by rw [hframe, hDU]; exact hFr
    have hFf' : IteratedFDerivBoundedOn (S.conformalFactor ∘ Q.map) D.domain 12 C := by rw [hDU]; exact hFf
    have hFρ'' : IteratedFDerivBoundedOn (fun y => σ * S.cutoff (Q.map y)) D.domain 12 C := by rw [hDU]; exact hFρ'
    have := hK' δ₀ n hT D (S.conformalFactor ∘ Q.map) (fun y => σ * S.cutoff (Q.map y)) hDU hFr' hFf' hFρ'' hDok
      (min r0 1) hr (min_le_right _ _) hP1 hloc
    rw [hD 0 h0, Q.map_zero] at this
    exact this.trans (le_max_right _ _)
  intro a x hx
  have hΦ : ‖c.matterField a x‖ ≤ K0 := by
    rw [← hux a x hx]
    have : Nonempty X := ⟨(𝒜.chart a).symm x⟩
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuousOn
    exact hmax _ ⟨p, fun q => hp (mem_univ q)⟩
  have hKμK : 0 ≤ Kμ * K0 ^ 2 := by positivity
  refine ⟨by linarith [abs_nonneg C], fun hxY hxl => ?_⟩
  have heq := congrArg WithLp.fst (hsol.2 a x hx)
  simp only [WithLp.toLp_fst, Pi.add_apply, WithLp.add_fst, Pi.zero_apply, sub_zero, ConformalStructureData.pinnedPerturbation,
    equationRhs] at heq
  have hfP : selfDualFieldStrength (S.metric.frame a) (c.potential a) x = bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x +
      bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings (c.matterField a x) (c.matterField a x) := by simp [QuaternionicRepresentation.curvatureResidual]
  rw [heq] at hfP
  have hcomp : ∀ b : Fin 3, ‖curvatureEquationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) (fun y => σ * 𝒜.localize S.cutoff a y)
      (𝒜.localize lam a) b (x, c.matterField a x)‖ ≤ 2 * (C' + 1) := by
    intro b
    simp only [curvatureEquationRhs, hxl, one_pow, sub_self, zero_smul, zero_add, one_mul, norm_smul,
      Real.norm_eq_abs]
    have hn := hT.norm_le_two (c.matterField a x)
    have hρ := hok.cutoff_mem_Icc ((𝒜.chart a).symm x)
    have hloc : 𝒜.localize S.cutoff a x = S.cutoff ((𝒜.chart a).symm x) := rfl
    by_cases h0 : S.cutoff ((𝒜.chart a).symm x) = 0
    · rw [hloc, h0]; simp; positivity
    have hΩ : (𝒜.chart a).symm x ∈ Ω := hok.tsupport_cutoff_subset (subset_tsupport _ h0)
    obtain ⟨Q, hQ, -⟩ := hA.exists_boundedChart _ hxY
    have hph := ((hC' S hok a x hx ⟨Q, hQ⟩).2.2.2 hΩ).2.1
    have hb : |quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x b| ≤ C' := by
      have := (PiLp.norm_apply_le (quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x) b).trans hph
      rwa [Real.norm_eq_abs] at this
    have hs : |unitSelfDualI b| ≤ 1 := by fin_cases b <;> simp [unitSelfDualI]
    have h1 : |σ * 𝒜.localize S.cutoff a x| ≤ 1 := by
      rw [hloc, abs_mul, abs_of_nonneg hσ0, abs_of_nonneg hρ.1]; nlinarith
    have h2 : |quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x b - unitSelfDualI b| ≤ C' + 1 :=
      (abs_sub _ _).trans (by linarith)
    rw [abs_mul]
    calc |σ * 𝒜.localize S.cutoff a x| * |quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x b - unitSelfDualI b| * ‖n (c.matterField a x)‖
        ≤ 1 * (C' + 1) * 2 := by gcongr
      _ = 2 * (C' + 1) := by ring
  have hPb : ∀ y : SelfDualTensor RankTwoGaugeAlgebra, (∀ b, ‖y b‖ ≤ 2 * (C' + 1)) → ‖y‖ ≤ 6 * (C' + 1) := by
    intro y hy
    refine (selfDualTensor_norm_le_sum_norm y).trans ?_
    rw [Fin.sum_univ_three]
    linarith [hy 0, hy 1, hy 2]
  have hXb : ‖(Xp a x (c.matterField a x)).fst‖ ≤ |C| :=
    (WithLp.norm_fst_le _ (Xp a x (c.matterField a x))).trans ((hXp.norm_le a x hx _).trans (le_abs_self C))
  have hΦ2 : Kμ * ‖c.matterField a x‖ ^ 2 ≤ Kμ * K0 ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΦ 2) hKμ0
  rw [hfP]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_scaledMomentMap_self_le _)).trans ?_
  refine (add_le_add (add_le_add (hPb _ fun b => ?_) hXb) hΦ2).trans ?_
  · rw [WithLp.ofLp_toLp]; exact hcomp b
  · linarith

instance instFactUniformBoundOfPerturbedSolution
    [Fact SpinorNormBoundAtLocalMax] [Fact QuasiChartPullbackExists] [Fact PinnedPerturbationAdmissible] [Fact ChartBoundsImplyCurvatureBounds] [Fact ScalarsCurrentsChartIndependent] [Fact AtlasPropertiesHold] :
    Fact UniformBoundOfPerturbedSolution := ⟨uniformBoundOfPerturbedSolution_holds⟩

end MonopoleEquations
