import MonopoleEquations.RoundFourSphere.ModuliChartStatements
import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BasedChartExistence
variable {r s : ℕ}

theorem tendstoSmoothLocally_congr {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter ι} {U : Set E} {f f' : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (he : ∀ᶠ n in l, f' n = f n) : TendstoSmoothLocally l U f' g := by
  refine ⟨h.isOpen, h.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  filter_upwards [hc ε hε, he] with n h1 h2
  rw [h2]; exact h1

theorem frame_flat_smoothOn_univ : Frame.flat.IsSmoothOn (univ : Set RealFourSpace) :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem isSmoothUnitaryOn_mul {g h : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g univ) (hh : IsSmoothUnitaryOn h univ) :
    IsSmoothUnitaryOn (fun y => h y * g y) univ :=
  ⟨hh.contDiffOn.mul hg.contDiffOn, fun x hx => Submonoid.mul_mem _ (hh.mem_unitary x hx) (hg.mem_unitary x hx)⟩

theorem basedIsomorphism_trans [Fact CurvatureGaugeCovariant] {v v' v'' : TwoChartConnection r s} {h0 h1 k0 k1 : RealFourSpace → GaugeAmbientAlgebra r s} (hv : v.IsSmoothAntiSelfDual)
    (h : v.BasedIsomorphism v' h0 h1) (k : v'.BasedIsomorphism v'' k0 k1) :
    v.BasedIsomorphism v'' (fun y => k0 y * h0 y) (fun y => k1 y * h1 y) where
  isSmoothUnitaryOn_chartZero := isSmoothUnitaryOn_mul h.isSmoothUnitaryOn_chartZero k.isSmoothUnitaryOn_chartZero
  isSmoothUnitaryOn_chartOne := isSmoothUnitaryOn_mul h.isSmoothUnitaryOn_chartOne k.isSmoothUnitaryOn_chartOne
  chartOne_apply_zero := by show k1 0 * h1 0 = 1; rw [h.chartOne_apply_zero, k.chartOne_apply_zero, mul_one]
  clutchingMap_eq y hy := by
    show k0 y * h0 y * v.clutchingMap y = v''.clutchingMap y * (k1 (quaternionNegInv y) * h1 (quaternionNegInv y))
    calc k0 y * h0 y * v.clutchingMap y = k0 y * (h0 y * v.clutchingMap y) := mul_assoc _ _ _
      _ = k0 y * (v'.clutchingMap y * h1 (quaternionNegInv y)) := by rw [h.clutchingMap_eq y hy]
      _ = (k0 y * v'.clutchingMap y) * h1 (quaternionNegInv y) := (mul_assoc _ _ _).symm
      _ = (v''.clutchingMap y * k1 (quaternionNegInv y)) * h1 (quaternionNegInv y) := by rw [k.clutchingMap_eq y hy]
      _ = v''.clutchingMap y * (k1 (quaternionNegInv y) * h1 (quaternionNegInv y)) := mul_assoc _ _ _
  potential_eq := by
    rw [k.potential_eq, h.potential_eq]; funext y
    exact ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ v.potential h0 frame_flat_smoothOn_univ hv.contDiff_potential.contDiffOn h.isSmoothUnitaryOn_chartZero).2.2.2.1
      k0 k.isSmoothUnitaryOn_chartZero (mem_univ y)
  potentialAtInfinity_eq := by
    rw [k.potentialAtInfinity_eq, h.potentialAtInfinity_eq]; funext y
    exact ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ v.potentialAtInfinity h1 frame_flat_smoothOn_univ hv.contDiff_potentialAtInfinity.contDiffOn h.isSmoothUnitaryOn_chartOne).2.2.2.1
      k1 k.isSmoothUnitaryOn_chartOne (mem_univ y)

theorem le_max_zero_mul_mul_of_le {a b C δ : ℝ} {K : NNReal} (h1 : a ≤ C * b) (h2 : b ≤ K * δ) (hb : 0 ≤ b) :
    a ≤ max C 0 * K * δ := by
  calc a ≤ C * b := h1
    _ ≤ max C 0 * b := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
    _ ≤ max C 0 * (K * δ) := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    _ = max C 0 * K * δ := (mul_assoc _ _ _).symm

end BasedChartExistence
end MonopoleEquations

namespace MonopoleEquations
namespace BasedChartExistence
variable {r s : ℕ}

set_option maxHeartbeats 1600000 in
theorem exists_chart_add_finrank_le_dimK [Fact BasedGaugeSliceBoundedDilationChart] [Fact FiniteIndexLinearConditions] [Fact ZeroSetCorrespondence] [Fact BasedGaugeActionCompatible] [Fact CompletionTopologyCompatible] [Fact CenterAndScaleSmooth]
    [Fact KernelFrameDerivDiffBoundedByNorm] [Fact InvariantFunctionalDerivCondition] [Fact HarmonicKernelFinrankLe] [Fact ExistsIsoOntoLimitBundle] [Fact CurvatureGaugeCovariant]
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual)
    (Γ : AntiSelfDualGaugeSystem v T) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : QuaternionicRepresentation r s V) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (N : TwoChartConnection r s → Z) (n : Γ.ConfigCompletion → Z) (hP : P.IsQuaternionicUnitary) (hn : ContDiff ℝ 1 n)
    (hnN : ∀ u, (Γ.connectionOfSection u).IsSmoothAntiSelfDual → n (Γ.toConfigCompletion u) = N (Γ.connectionOfSection u))
    (hinv : ∀ v' v'' h0 h1, v'.IsSmoothAntiSelfDual → v''.IsSmoothAntiSelfDual → v'.BasedIsomorphism v'' h0 h1 → N v'' = N v') (hon : v.CurveDerivativesSpan N) :
    ∃ d, d + Module.finrank ℝ Z ≤ v.codiffSelfDualKernelDim ∧ v.HasBoundedDistortionLocalChart P (fun v' => N v' = N v) d := by
  obtain ⟨hPre, hF0, hT, hδd, hinj, hdense, -, -⟩ := (Fact.out : FiniteIndexLinearConditions) X T r s v hv Γ
  obtain ⟨hvx0, hok, hzero, hsurj, -, hιinj⟩ := (Fact.out : ZeroSetCorrespondence) X T r s v hv Γ
  obtain ⟨hiso1, -, hiso3⟩ := (Fact.out : BasedGaugeActionCompatible) X T r s v hv Γ
  obtain ⟨htop1, htop2, -⟩ := (Fact.out : CompletionTopologyCompatible) X T r s v hv Γ
  obtain ⟨nm, hnm, hnmeq⟩ := (Fact.out : CenterAndScaleSmooth) X T r s v hv Γ
  obtain ⟨m, U, o, hU, hON, hoLip⟩ := (Fact.out : KernelFrameDerivDiffBoundedByNorm) X T r s v hv Γ V P hP
  have hsd : HasStrictFDerivAt n (fderiv ℝ n 0) 0 := hn.contDiffAt.hasStrictFDerivAt one_ne_zero
  obtain ⟨hdn1, hdn2⟩ := (Fact.out : InvariantFunctionalDerivCondition) X T r s v hv Γ Z N n (fderiv ℝ n 0) hsd.hasFDerivAt hnN
    hinv hon
  obtain ⟨W, H, d, hWS, hHfin, hH, hHξ, hdim, hchart⟩ := (Fact.out : BasedGaugeSliceBoundedDilationChart) _ _ _ _ Z (InfinitesimalGaugeAlgebra r s)
    Γ.completedRealization.gaugeGroup Γ.gaugeSystem 0 0 Γ.evalAtInfinity Γ.smoothAdjointSections n (fderiv ℝ n 0) hPre hF0 hT hδd hinj hdense hsd hdn1 hdn2
  refine ⟨d, ?_, ?_⟩
  · have := (Fact.out : HarmonicKernelFinrankLe) X T r s v hv Γ H hHfin (fun a ha => ⟨(hH a ha).1, hWS (hH a ha).2⟩) hHξ
    rw [hdim]; convert this using 2
  obtain ⟨K1, t, ht, hLip⟩ := (hnm.contDiffAt (x := (0 : Γ.ConfigCompletion))).exists_lipschitzOnWith
  obtain ⟨D, c0, K, hDb, hcLip, hcD, hcov⟩ := hchart (U ∩ t) (Filter.inter_mem hU ht)
  simp only [sub_zero] at hcD hcov
  let uf : StandardInnerSpace d → Γ.smoothConfigSections := fun ζ => Classical.epsilon (fun u => Γ.toConfigCompletion u = c0 ζ)
  have hιuf : ∀ ζ ∈ D, Γ.toConfigCompletion (uf ζ) = c0 ζ := fun ζ hζ =>
    Classical.epsilon_spec (hzero (c0 ζ) (hcD ζ hζ).2.1 (hWS (hcD ζ hζ).2.2))
  have hokuf : ∀ ζ ∈ D, (Γ.connectionOfSection (uf ζ)).IsSmoothAntiSelfDual := fun ζ hζ =>
    (hok _).1 (by rw [hιuf ζ hζ]; exact (hcD ζ hζ).2.1)
  have hUuf : ∀ ζ ∈ D, Γ.toConfigCompletion (uf ζ) ∈ U := fun ζ hζ => by rw [hιuf ζ hζ]; exact (hcD ζ hζ).1.1
  have hdist : ∀ ζ ∈ D, ∀ ζ' ∈ D, ‖Γ.toConfigCompletion (uf ζ) - Γ.toConfigCompletion (uf ζ')‖ ≤ K * dist ζ ζ' := fun ζ hζ ζ' hζ' => by
    rw [hιuf ζ hζ, hιuf ζ' hζ', ← dist_eq_norm]; exact hcLip.dist_le_mul ζ hζ ζ' hζ'
  refine ⟨m, D, fun ζ => Γ.connectionOfSection (uf ζ), fun ζ => o (uf ζ), hDb,
    fun ζ hζ => ⟨hokuf ζ hζ, rfl, hON _ (hUuf ζ hζ) (hokuf ζ hζ)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ hL
    obtain ⟨C, hC⟩ := htop1 L hL
    exact ⟨max C 0 * K, fun ζ hζ ζ' hζ' x hx j hj =>
      le_max_zero_mul_mul_of_le (hC _ _ x hx j hj).1 (hdist ζ hζ ζ' hζ') (norm_nonneg _)⟩
  · intro L _ hL
    obtain ⟨C, hC⟩ := htop1 L hL
    exact ⟨max C 0 * K, fun ζ hζ ζ' hζ' x hx j hj =>
      le_max_zero_mul_mul_of_le (hC _ _ x hx j hj).2 (hdist ζ hζ ζ' hζ') (norm_nonneg _)⟩
  · intro i L _ hL
    obtain ⟨C, hC⟩ := hoLip L hL
    exact ⟨max C 0 * K, fun ζ hζ ζ' hζ' x hx j hj =>
      le_max_zero_mul_mul_of_le (hC _ _ (hUuf ζ hζ) (hUuf ζ' hζ') (hokuf ζ hζ) (hokuf ζ' hζ') i x hx j hj) (hdist ζ hζ ζ' hζ')
        (norm_nonneg _)⟩
  · have hL2 : LipschitzOnWith (K1 * K) (fun ζ => nm (c0 ζ)) D :=
      hLip.comp hcLip (fun ζ hζ => (hcD ζ hζ).1.2)
    refine ⟨K1 * K, LipschitzOnWith.of_dist_le_mul fun ζ hζ ζ' hζ' => ?_⟩
    have e : ∀ ζ ∈ D, (Γ.connectionOfSection (uf ζ)).energy = (nm (c0 ζ)).2 := fun ζ hζ => by
      rw [← hιuf ζ hζ, hnmeq _ (hokuf ζ hζ)]
    simp only
    rw [e ζ hζ, e ζ' hζ']
    exact (by rw [Prod.dist_eq]; exact le_max_right _ _ : dist (nm (c0 ζ)).2 (nm (c0 ζ')).2 ≤ dist (nm (c0 ζ)) (nm (c0 ζ'))).trans (hL2.dist_le_mul ζ hζ ζ' hζ')
  · intro ι l w hw hg hA0 hA1
    obtain ⟨w', hw', hA0', hA1'⟩ := (Fact.out : ExistsIsoOntoLimitBundle) r s v hv ι l w (hw.mono fun n h => h.1) hg hA0 hA1
    let un : ι → Γ.smoothConfigSections := fun n => Classical.epsilon (fun u => Γ.connectionOfSection u = w' n)
    have hun : ∀ᶠ n in (l : Filter ι), Γ.connectionOfSection (un n) = w' n :=
      hw'.mono fun n h => Classical.epsilon_spec (hsurj _ h.1 h.2.1)
    have ht0 := htop2 ι l un (tendstoSmoothLocally_congr hA0' (hun.mono fun n h => by simp only [h]))
      (tendstoSmoothLocally_congr hA1' (hun.mono fun n h => by simp only [h]))
    have hn0 : n 0 = N v := by
      have := hnN 0 (by rw [hvx0]; exact hv)
      rwa [map_zero, hvx0] at this
    filter_upwards [hw, hw', hun, ht0.eventually hcov] with k h1 h2 h3 h4
    obtain ⟨ξ, hev, hδ, himp⟩ := h4
    obtain ⟨a0, a1, ha⟩ := h2.2.2
    have hFx : Γ.gaugeSystem.fieldEquation 0 (Γ.toConfigCompletion (un k)) = 0 := (hok _).2 (by rw [h3]; exact h2.1)
    have hFa := hiso3 (Γ.gaugeSystem.expMap ξ) _ hFx
    have hδ' : Γ.gaugeSystem.gaugeFixing 0 0 (Γ.gaugeSystem.action 0 (Γ.gaugeSystem.expMap ξ) (Γ.toConfigCompletion (un k))) ∈ Γ.smoothAdjointSections := hWS hδ
    obtain ⟨u', hu'⟩ := hzero (Γ.gaugeSystem.action 0 (Γ.gaugeSystem.expMap ξ) (Γ.toConfigCompletion (un k))) hFa hδ'
    obtain ⟨k0, k1, hk⟩ := hiso1 ξ (un k) u' hev hu'.symm
    have hu'asd : (Γ.connectionOfSection u').IsSmoothAntiSelfDual := (hok u').1 (by rw [hu']; exact hFa)
    have hneq : n (Γ.gaugeSystem.action 0 (Γ.gaugeSystem.expMap ξ) (Γ.toConfigCompletion (un k))) = n 0 := by
      rw [← hu', hnN u' hu'asd, hn0, hinv _ _ _ _ (by rw [h3]; exact h2.1) hu'asd hk, h3,
        hinv _ _ _ _ h1.1 h2.1 ha, h1.2]
    obtain ⟨ζ, hζ, hcζ⟩ := himp hFa hneq
    have huf : uf ζ = u' := hιinj (by rw [hιuf ζ hζ, hcζ, hu'])
    rw [h3] at hk
    refine ⟨ζ, hζ, fun y => k0 y * a0 y, fun y => k1 y * a1 y, ?_⟩
    show (w k).BasedIsomorphism (Γ.connectionOfSection (uf ζ)) _ _
    rw [huf]
    exact basedIsomorphism_trans h1.1 ha hk
end BasedChartExistence
end MonopoleEquations

namespace MonopoleEquations
open BasedChartExistence in
theorem invariantLevelSetChart_holds [Fact BasedGaugeSliceBoundedDilationChart] [Fact FiniteIndexLinearConditions] [Fact ZeroSetCorrespondence] [Fact BasedGaugeActionCompatible] [Fact CompletionTopologyCompatible]
    [Fact CenterAndScaleSmooth] [Fact KernelFrameDerivDiffBoundedByNorm] [Fact InvariantFunctionalDerivCondition] [Fact HarmonicKernelFinrankLe] [Fact ExistsIsoOntoLimitBundle] [Fact CurvatureGaugeCovariant] : InvariantLevelSetHasLocalChart := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ V _ _ _ P Z _ _ _ N n hP hn hnN hinv hon
  exact exists_chart_add_finrank_le_dimK T hv Γ P N n hP hn hnN hinv hon

instance instFactInvariantLevelSetHasLocalChart
    [Fact BasedGaugeSliceBoundedDilationChart] [Fact FiniteIndexLinearConditions] [Fact ZeroSetCorrespondence] [Fact BasedGaugeActionCompatible] [Fact CompletionTopologyCompatible]
    [Fact CenterAndScaleSmooth] [Fact KernelFrameDerivDiffBoundedByNorm] [Fact InvariantFunctionalDerivCondition] [Fact HarmonicKernelFinrankLe] [Fact ExistsIsoOntoLimitBundle] [Fact CurvatureGaugeCovariant] :
    Fact InvariantLevelSetHasLocalChart := ⟨invariantLevelSetChart_holds⟩
end MonopoleEquations
