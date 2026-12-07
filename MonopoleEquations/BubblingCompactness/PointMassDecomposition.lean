import MonopoleEquations.BubblingCompactness.EnergyIntegralConvergence
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassDecomposition

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] {𝒜 : FiniteAtlas X} {S : Finset X}
  {a : X → Fin 𝒜.numCharts} {ρb : X → ℝ} {β : X → X → ℝ}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {ι : Type} {l : Ultrafilter ι} {M' : CompatibleMetric B} {Bn : ι → LiftedPrincipalBundle P 𝒜}
  {M : ∀ n, CompatibleMetric (Bn n)} {c : ι → Configuration 𝒜 r s V} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {c' : Configuration 𝒜 r s V}

theorem exists_multiplicity_tendsto_integral_factorNormSq_ball [Fact GaugeInvariantsConverge] [Fact EnergyLossQuantizedInBall] (hP : P.IsQuaternionicUnitary)
    (hchart : ConvergesChartwiseOff (l : Filter ι) M' M c (↑S) g c') (hB : IsolatingBumpFamily 𝒜 S a ρb β)
    (hBF : ∀ p ∈ S, ∃ κ E, BoundedEnergyOnBall (l : Filter ι) (fun n => (M n).localConfiguration (c n) (a p))
      (𝒜.chart (a p) p) (2 * ρb p) (M'.frame (a p)) κ E) :
    ∃ m : X → GaugeFactor r s → ℕ, (∀ p f, f.isRight → m p f = 0) ∧ ∀ p ∈ S,
      ((∀ f, m p f = 0) → ∀ ε > 0, ∃ ρ ∈ Ioo 0 (2 * ρb p), ∀ᶠ n in (l : Filter ι),
        (∫ y in Metric.ball (𝒜.chart (a p) p) ρ, ((M n).localConfiguration (c n) (a p)).fieldStrengthNormSq y) ≤ ε) ∧
      ∀ ψ : RealFourSpace → ℝ, ContinuousOn ψ (Metric.ball (𝒜.chart (a p) p) (2 * ρb p)) →
        ∀ K ⊆ Metric.ball (𝒜.chart (a p) p) (2 * ρb p), IsCompact K →
        (∀ y ∈ Metric.ball (𝒜.chart (a p) p) (2 * ρb p) \ K, ψ y = 0) → ∀ f,
        Tendsto (fun n => ∫ y in Metric.ball (𝒜.chart (a p) p) (2 * ρb p), ψ y *
            (factorNormSq f (selfDualFieldStrength ((M n).frame (a p)) ((c n).potential (a p)) y) * ((M n).frame (a p)).volumeDensity y)) l
          (𝓝 (∫ y in Metric.ball (𝒜.chart (a p) p) (2 * ρb p), ψ y *
            (factorNormSq f (selfDualFieldStrength (M'.frame (a p)) (c'.potential (a p)) y) * (M'.frame (a p)).volumeDensity y))) ∧
        Tendsto (fun n => ∫ y in Metric.ball (𝒜.chart (a p) p) (2 * ρb p), ψ y *
            (factorNormSq f (antiSelfDualFieldStrength ((M n).frame (a p)) ((c n).potential (a p)) y) * ((M n).frame (a p)).volumeDensity y)) l
          (𝓝 ((∫ y in Metric.ball (𝒜.chart (a p) p) (2 * ρb p), ψ y *
            (factorNormSq f (antiSelfDualFieldStrength (M'.frame (a p)) (c'.potential (a p)) y) * (M'.frame (a p)).volumeDensity y)) +
            8 * Real.pi ^ 2 * m p f * ψ (𝒜.chart (a p) p))) := by
  have key : ∀ p, ∃ mp : GaugeFactor r s → ℕ, (∀ f, f.isRight → mp f = 0) ∧ (p ∈ S →
      ((∀ f, mp f = 0) → ∀ ε > 0, ∃ ρ ∈ Ioo 0 (2 * ρb p), ∀ᶠ n in (l : Filter ι),
        (∫ y in Metric.ball (𝒜.chart (a p) p) ρ, ((M n).localConfiguration (c n) (a p)).fieldStrengthNormSq y) ≤ ε) ∧
      ∀ ψ : RealFourSpace → ℝ, ContinuousOn ψ (Metric.ball (𝒜.chart (a p) p) (2 * ρb p)) →
        ∀ K ⊆ Metric.ball (𝒜.chart (a p) p) (2 * ρb p), IsCompact K →
        (∀ y ∈ Metric.ball (𝒜.chart (a p) p) (2 * ρb p) \ K, ψ y = 0) → ∀ f,
        Tendsto (fun n => ∫ y in Metric.ball (𝒜.chart (a p) p) (2 * ρb p), ψ y *
            (factorNormSq f (selfDualFieldStrength ((M n).frame (a p)) ((c n).potential (a p)) y) * ((M n).frame (a p)).volumeDensity y)) l
          (𝓝 (∫ y in Metric.ball (𝒜.chart (a p) p) (2 * ρb p), ψ y *
            (factorNormSq f (selfDualFieldStrength (M'.frame (a p)) (c'.potential (a p)) y) * (M'.frame (a p)).volumeDensity y))) ∧
        Tendsto (fun n => ∫ y in Metric.ball (𝒜.chart (a p) p) (2 * ρb p), ψ y *
            (factorNormSq f (antiSelfDualFieldStrength ((M n).frame (a p)) ((c n).potential (a p)) y) * ((M n).frame (a p)).volumeDensity y)) l
          (𝓝 ((∫ y in Metric.ball (𝒜.chart (a p) p) (2 * ρb p), ψ y *
            (factorNormSq f (antiSelfDualFieldStrength (M'.frame (a p)) (c'.potential (a p)) y) * (M'.frame (a p)).volumeDensity y)) +
            8 * Real.pi ^ 2 * mp f * ψ (𝒜.chart (a p) p)))) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨κ, E, hbf⟩ := hBF p hp
      set z := 𝒜.chart (a p) p with hz
      have hsub : Metric.ball z (2 * ρb p) \ {z} ⊆ 𝒜.chartTargetOver (↑S)ᶜ (a p) := by
        rintro x ⟨hx, hxz⟩
        refine ⟨hB.ball_subset_chartTarget p hp hx, fun hxS => hxz ?_⟩
        have hxT : x ∈ (𝒜.chart (a p)).target := hB.ball_subset_chartTarget p hp hx
        have hq := hB.eq_of_mem_ball p hp _ (Finset.mem_coe.mp hxS)
          ((𝒜.chart (a p)).map_target hxT) (by rw [(𝒜.chart (a p)).right_inv hxT]; exact hx)
        rw [← (𝒜.chart (a p)).right_inv hxT, hq]
        exact Set.mem_singleton _
      have hconv := ((Fact.out : GaugeInvariantsConverge) r s V P (fun _ => 0) hP ι l _ _ _ (hchart.convergesAfterGauge (a p))).2.2.1
        _ hsub (isOpen_ball.sdiff isClosed_singleton)
      have hA : ContDiffOn ℝ ∞ (c'.potential (a p)) (Metric.ball z (2 * ρb p)) :=
        (hchart.isSmooth_potential (a p)).mono (hB.ball_subset_chartTarget p hp)
      obtain ⟨m, h1, h2, h3⟩ := (Fact.out : EnergyLossQuantizedInBall) r s V P (fun _ => 0) hP ι l
        (fun n => (M n).localConfiguration (c n) (a p)) (fun n => g n (a p)) z (2 * ρb p) (M'.frame (a p)) κ E
        (c'.potential (a p)) (c'.matterField (a p)) hbf hA hconv
      exact ⟨m, h1, fun _ => ⟨h2, fun ψ hψ K hK hKc hψ0 f => h3 ψ hψ K hK hKc hψ0 f⟩⟩
    · exact ⟨0, fun _ _ => rfl, fun h => absurd h hp⟩
  choose m hm using key
  exact ⟨m, fun p => (hm p).1, fun p hp => (hm p).2 hp⟩

theorem tendsto_integral_remainderPieceInChart_factorNormSq [Fact GaugeInvariantsConverge] [Fact EquationsPassToSmoothLimit] [Fact TendstoSmoothLocallyProperties] (hatlasAdm : 𝒜.IsAdmissible) (hP : P.IsQuaternionicUnitary)
    (hchart : ConvergesChartwiseOff (l : Filter ι) M' M c (↑S) g c') (hB : IsolatingBumpFamily 𝒜 S a ρb β) {φ : X → ℝ}
    (hφ : Continuous φ) {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) (b : Fin 𝒜.numCharts) (f : GaugeFactor r s) :
    Tendsto (fun n => ∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x *
        (factorNormSq f (selfDualFieldStrength ((M n).frame b) ((c n).potential b) x) * ((M n).frame b).volumeDensity x)) (l : Filter ι)
      (𝓝 (∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x *
        (factorNormSq f (selfDualFieldStrength (M'.frame b) (c'.potential b) x) * (M'.frame b).volumeDensity x))) ∧
    Tendsto (fun n => ∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x *
        (factorNormSq f (antiSelfDualFieldStrength ((M n).frame b) ((c n).potential b) x) * ((M n).frame b).volumeDensity x)) (l : Filter ι)
      (𝓝 (∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x *
        (factorNormSq f (antiSelfDualFieldStrength (M'.frame b) (c'.potential b) x) * (M'.frame b).volumeDensity x))) := by
  obtain ⟨K, hK, hKU, hc, h0⟩ := exists_isCompact_support_remainderPieceInChart hatlasAdm hB hφ hχ b
  exact IntegralLimitUniformConvergence.tendsto_integral_factorNormSq_of_convergesAfterGauge hP (hchart.convergesAfterGauge b) hK hKU hc h0 f

theorem exists_multiplicity_tendsto_integral_and_topologicalCharge [Fact GaugeInvariantsConverge] [Fact EquationsPassToSmoothLimit] [Fact TendstoSmoothLocallyProperties] [Fact EnergyLossQuantizedInBall] [Fact IntegratedEnergyIdentities]
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact FieldEquationTransitionCovariance] [BorelSpace X] (hP : P.IsQuaternionicUnitary)
    (B' : LiftedPrincipalBundle P 𝒜) (M₁ : CompatibleMetric B') (hchart : ConvergesChartwiseOff (l : Filter ι) M' M c (↑S) g c')
    (hM₁e : M₁.frame = M'.frame) (hM₁c : M₁.IsSmoothConfiguration c')
    (hball : ∀ p ∈ S, ∃ a, p ∈ (𝒜.chart a).source ∧
      ∃ R κ E, BoundedEnergyOnBall (l : Filter ι) (fun n => (M n).localConfiguration (c n) a) (𝒜.chart a p) R (M'.frame a) κ E) :
    ∃ m : X → GaugeFactor r s → ℕ, (∀ p f, f.isRight → m p f = 0) ∧
    (∀ p ∈ S, m p = 0 → ∀ a, p ∈ (𝒜.chart a).source →
      𝒜.chart a p ∉ concentrationSet l (fun n => ((M n).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a)) ∧
    (∀ φ : X → ℝ, Continuous φ → ∀ f,
      Tendsto (fun n => (M n).frameGeometry.integral fun a x =>
          𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength ((M n).frame a) ((c n).potential a) x)) l
        (𝓝 (M₁.frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength (M₁.frame a) (c'.potential a) x))) ∧
      Tendsto (fun n => (M n).frameGeometry.integral fun a x =>
          𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength ((M n).frame a) ((c n).potential a) x)) l
        (𝓝 ((M₁.frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength (M₁.frame a) (c'.potential a) x)) +
          ∑ p ∈ S, 8 * Real.pi ^ 2 * m p f * φ p))) ∧
    ∀ f, Tendsto (fun n => (M n).topologicalCharge f (c n).potential) l
      (𝓝 (M₁.topologicalCharge f c'.potential - ∑ p ∈ S, (m p f : ℝ))) := by
  have hatlasAdm : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hball2 : ∀ p, ∃ a : Fin 𝒜.numCharts, p ∈ S → p ∈ (𝒜.chart a).source ∧
      ∃ R κ E, BoundedEnergyOnBall (l : Filter ι) (fun n => (M n).localConfiguration (c n) a) (𝒜.chart a p) R (M'.frame a) κ E := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨a, h⟩ := hball p hp; exact ⟨a, fun _ => h⟩
    · exact ⟨𝒜.chartIndex p, fun h => absurd h hp⟩
  choose a ha0 using hball2
  have ha : ∀ p ∈ S, p ∈ (𝒜.chart (a p)).source := fun p hp => (ha0 p hp).1
  choose! R κ E hBF using fun p hp => (ha0 p hp).2
  obtain ⟨ρb, β, hB, hrR⟩ := exists_isolatingBumpFamily 𝒜 S a ha R (fun p hp => (hBF p hp).radius_pos)
  have hBF' : ∀ p ∈ S, ∃ κ E, BoundedEnergyOnBall (l : Filter ι) (fun n => (M n).localConfiguration (c n) (a p))
      (𝒜.chart (a p) p) (2 * ρb p) (M'.frame (a p)) κ E :=
    fun p hp => ⟨κ p, E p, boundedEnergyOnBall_mono_radius (hBF p hp) (by linarith [hB.radius_pos p hp]) (hrR p hp)⟩
  obtain ⟨m, hright, hm⟩ := exists_multiplicity_tendsto_integral_factorNormSq_ball hP hchart hB hBF'
  have hcfg : ∀ᶠ n in (l : Filter ι), (M n).IsSmoothConfiguration (c n) := hchart.convergentFrameFamily.eventually_sameSpin_isSmoothConfiguration.mono fun n h => h.2
  obtain ⟨χ, hχ⟩ := hatlasAdm.exists_isPartitionOfUnity
  have hA1 := (@Fact.out HasSmoothOperations _) M₁ (fun _ => 0) hP
  have hGn : ∀ n, (M n).frameGeometry.IntegralProperties := fun n => (@Fact.out IntegralPropertiesHold _) (M n).frameGeometry
  have hG1 : M₁.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M₁.frameGeometry
  have hGe : ∀ b, M₁.frameGeometry.frame b = M'.frame b := fun b => congrFun hM₁e b
  have hlim : ∀ φ : X → ℝ, Continuous φ → ∀ f,
      Tendsto (fun n => (M n).frameGeometry.integral fun a x =>
          𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength ((M n).frame a) ((c n).potential a) x)) l
        (𝓝 (M₁.frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength (M'.frame a) (c'.potential a) x))) ∧
      Tendsto (fun n => (M n).frameGeometry.integral fun a x =>
          𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength ((M n).frame a) ((c n).potential a) x)) l
        (𝓝 ((M₁.frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength (M'.frame a) (c'.potential a) x)) +
          ∑ p ∈ S, 8 * Real.pi ^ 2 * m p f * φ p)) := by
    intro φ hφ f
    have hwP : ∀ᶠ n in (l : Filter ι),
        𝒜.IsContinuous (fun b x => factorNormSq f (selfDualFieldStrength ((M n).frame b) ((c n).potential b) x)) :=
      hcfg.mono fun n hc => ((@Fact.out HasSmoothOperations _) (M n) (fun _ => 0) hP).isContinuous_factorNormSq_of_selfDual
        (((@Fact.out HasSmoothOperations _) (M n) (fun _ => 0) hP).isSmoothSection_selfDualFieldStrength hc.isConnection) f
    have hwM : ∀ᶠ n in (l : Filter ι),
        𝒜.IsContinuous (fun b x => factorNormSq f (antiSelfDualFieldStrength ((M n).frame b) ((c n).potential b) x)) :=
      hcfg.mono fun n hc => ((@Fact.out HasSmoothOperations _) (M n) (fun _ => 0) hP).isContinuous_factorNormSq_of_antiSelfDual
        (((@Fact.out HasSmoothOperations _) (M n) (fun _ => 0) hP).isSmoothSection_antiSelfDualFieldStrength hc.isConnection) f
    have hwP' : 𝒜.IsContinuous (fun b x => factorNormSq f (selfDualFieldStrength (M'.frame b) (c'.potential b) x)) := by
      have := hA1.isContinuous_factorNormSq_of_selfDual (hA1.isSmoothSection_selfDualFieldStrength hM₁c.isConnection) f; rwa [hM₁e] at this
    have hwM' : 𝒜.IsContinuous (fun b x => factorNormSq f (antiSelfDualFieldStrength (M'.frame b) (c'.potential b) x)) := by
      have := hA1.isContinuous_factorNormSq_of_antiSelfDual (hA1.isSmoothSection_antiSelfDualFieldStrength hM₁c.isConnection) f; rwa [hM₁e] at this
    have hpc := fun p (hp : p ∈ S) => (hm p hp).2 (localizedPieceInChart 𝒜 a β φ p)
      ((continuousOn_localizedPieceInChart hB hφ hp).mono (hB.ball_subset_chartTarget p hp)) (closedBall (𝒜.chart (a p) p) (ρb p))
      (closedBall_subset_ball (by linarith [hB.radius_pos p hp])) (isCompact_closedBall _ _)
      (fun y hy => localizedPieceInChart_eq_zero_of_not_mem_closedBall hB φ hp (hB.ball_subset_chartTarget p hp hy.1) hy.2) f
    constructor
    · have h := tendsto_integral_of_tendsto_pieces_of_tendsto_remainders hatlasAdm hB hφ hχ (Gn := fun n => (M n).frameGeometry) (G' := M₁.frameGeometry) hGn hG1
        hwP hwP' M'.frame hGe 0 (fun p hp => by
          simp only [Pi.zero_apply, zero_mul, add_zero]; exact (hpc p hp).1)
        (fun b => (tendsto_integral_remainderPieceInChart_factorNormSq hatlasAdm hP hchart hB hφ hχ b f).1)
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact h
    · exact tendsto_integral_of_tendsto_pieces_of_tendsto_remainders hatlasAdm hB hφ hχ (Gn := fun n => (M n).frameGeometry) (G' := M₁.frameGeometry) hGn hG1
        hwM hwM' M'.frame hGe (fun p => 8 * Real.pi ^ 2 * (m p f : ℝ)) (fun p hp => by
          have := (hpc p hp).2; rw [localizedPieceInChart_center hB φ hp] at this; exact this)
        (fun b => (tendsto_integral_remainderPieceInChart_factorNormSq hatlasAdm hP hchart hB hφ hχ b f).2)
  refine ⟨m, hright, ?_, fun φ hφ f => ?_, fun f => ?_⟩
  · intro p hp hm0 b hpb
    refine not_mem_concentrationSet_chart_of_integral_ball_le hcfg (a p) b (ha p hp) hpb fun ε hε => ?_
    obtain ⟨ρ, hρ, hn⟩ := (hm p hp).1 (fun f => congrFun hm0 f) ε hε
    obtain ⟨κ', E', hbf⟩ := hBF' p hp
    refine ⟨ρ, hρ.1, ?_⟩
    filter_upwards [hn, hbf.eventually_isSmooth_and_bounded] with n h1 h2
    exact ⟨h2.2.2.1.mono_set (ball_subset_ball hρ.2.le), h1⟩
  · rw [hM₁e]; exact hlim φ hφ f
  · have hone : ∀ (G : OrthonormalFrameMetric 𝒜) (w : 𝒜.LocalFamily ℝ),
        G.integral (fun b x => 𝒜.localize (fun _ => (1 : ℝ)) b x * w b x) = G.integral w := fun G w => by
      congr 1; funext b x; simp [FiniteAtlas.localize]
    obtain ⟨hp1, hm1⟩ := hlim (fun _ => 1) continuous_const f
    simp only [hone] at hp1 hm1
    have hpi : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    have hE1 := ((@Fact.out IntegratedEnergyIdentities _) M₁ (fun _ => 0) hP).2.1 c'.potential hM₁c.isConnection f
    rw [hM₁e] at hE1
    have key := ((hp1.sub hm1).div_const (8 * Real.pi ^ 2)).congr' (hcfg.mono fun n hc => by
      have hEn := ((@Fact.out IntegratedEnergyIdentities _) (M n) (fun _ => 0) hP).2.1 (c n).potential hc.isConnection f
      exact ((eq_div_iff hpi).mpr (by rw [mul_comm]; exact hEn)).symm)
    convert key using 2
    rw [eq_div_iff hpi]
    simp only [mul_one, ← Finset.mul_sum]
    linear_combination hE1

end PointMassDecomposition

theorem energyLossQuantized_holds [Fact GaugeInvariantsConverge] [Fact EquationsPassToSmoothLimit] [Fact TendstoSmoothLocallyProperties] [Fact EnergyLossQuantizedInBall] [Fact IntegratedEnergyIdentities]
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact FieldEquationTransitionCovariance] : EnergyLossQuantizedAtFinitePoints := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M' Bn M c hP S g c' B' M₁ hchart hM₁e hM₁c hball
  exact PointMassDecomposition.exists_multiplicity_tendsto_integral_and_topologicalCharge hP B' M₁ hchart hM₁e hM₁c hball

instance instFactRootBubbleDecomposition
    [Fact GaugeInvariantsConverge] [Fact EquationsPassToSmoothLimit] [Fact TendstoSmoothLocallyProperties] [Fact EnergyLossQuantizedInBall] [Fact IntegratedEnergyIdentities]
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact FieldEquationTransitionCovariance] : Fact EnergyLossQuantizedAtFinitePoints := ⟨energyLossQuantized_holds⟩

end MonopoleEquations
