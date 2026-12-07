import MonopoleEquations.BubblingCompactness.FieldSpinorCompactnessStatements
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConcentrationAcrossCharts

theorem volume_real_ball (x : RealFourSpace) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem eventually_mul_volume_real_ball_lt (x : RealFourSpace) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), K * volume.real (ball x r) < ε := by
  have ht : Tendsto (fun r : ℝ => K * (r ^ 4 * volume.real (ball (0 : RealFourSpace) 1))) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun r : ℝ => K * (r ^ 4 * volume.real (ball (0 : RealFourSpace) 1))) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ht.eventually (gt_mem_nhds hε)),
    self_mem_nhdsWithin]
    with r hr hr0
  rwa [volume_real_ball x hr0]

theorem norm_sq_piLp_two_eq_sum {κ W : Type} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : PiLp 2 (fun _ : κ => W)) : ‖w‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

theorem fieldStrengthNormSq_eq_norm_sq {r s : ℕ} {V : Type} (D : LocalConfiguration r s V) (x : RealFourSpace) : D.fieldStrengthNormSq x = ‖fieldStrength D.frame D.potential x‖ ^ 2 := by
  rw [norm_sq_piLp_two_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_piLp_two_eq_sum]; rfl

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {ι : Type} {l : Ultrafilter ι}

theorem chart_not_mem_concentrationSet_of_fieldJetBound [Fact AtlasPropertiesHold] [Fact FieldEquationTransitionCovariance] {Bn : ι → LiftedPrincipalBundle P 𝒜} {M : ∀ n, CompatibleMetric (Bn n)}
    {c : ι → Configuration 𝒜 r s V}
    (hcfg : ∀ᶠ n in (l : Filter ι), (M n).IsSmoothConfiguration (c n)) {a b : Fin 𝒜.numCharts} {p : X}
    (hpa : p ∈ (𝒜.chart a).source) (hpb : p ∈ (𝒜.chart b).source)
    (hjet : ∃ ρ > 0, ∀ d, ∃ t, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball (𝒜.chart b p) ρ,
      ((M n).localConfiguration (c n) b).FieldJetBound P d y t) :
    𝒜.chart a p ∉ concentrationSet (l : Filter ι) (fun n => ((M n).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a) := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  rintro ⟨-, ε, hε, hconc⟩
  obtain ⟨ρ, hρ, hj⟩ := hjet
  obtain ⟨t₀, ht⟩ := hj 2
  have hψ0 : 𝒜.transition a b (𝒜.chart a p) = 𝒜.chart b p := by
    simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart a).left_inv hpa]
  set N := 𝒜.overlap a b ∩ 𝒜.transition a b ⁻¹' ball (𝒜.chart b p) ρ with hN
  have hNo : IsOpen N :=
    (hA.contDiffOn_transition a b).continuousOn.isOpen_inter_preimage (hA.isOpen_overlap a b) isOpen_ball
  have hx0N : 𝒜.chart a p ∈ N := ⟨⟨(𝒜.chart a).map_source hpa, by
    simp only [mem_preimage, (𝒜.chart a).left_inv hpa]; exact hpb⟩, by
    rw [mem_preimage, hψ0]; exact mem_ball_self hρ⟩
  obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.1 hNo _ hx0N
  set K := 16 * (t₀ ^ 2) ^ 2 with hK
  have hbd : ∀ᶠ n in (l : Filter ι), ∀ x ∈ N, ((M n).localConfiguration (c n) a).fieldStrengthNormSq x ≤ K := by
    filter_upwards [ht, hcfg] with n hn hc x hxN
    have htr := ((@Fact.out FieldEquationTransitionCovariance _ : FieldEquationTransitionCovariance).fieldStrength_transition ((M n).isTransition a b) (hc.isConnection.smooth b)
      (fun x hx => hc.isConnection.eq_transitionPotential a b x hx) x hxN.1).2.2.2.2.2.2
    rw [fieldStrengthNormSq_eq_norm_sq]
    change ‖fieldStrength ((M n).frame a) ((c n).potential a) x‖ ^ 2 ≤ K
    rw [htr]
    change ‖fieldStrength ((M n).localConfiguration (c n) b).frame ((M n).localConfiguration (c n) b).potential (𝒜.transition a b x)‖ ^ 2 ≤ K
    rw [← fieldStrengthNormSq_eq_norm_sq ((M n).localConfiguration (c n) b)]
    have hJ := hn _ hxN.2
    have hF : ∀ i j, ‖((M n).localConfiguration (c n) b).fieldStrengthComponent i j (𝒜.transition a b x)‖ ^ 2 ≤ (t₀ ^ 2) ^ 2 := fun i j =>
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [iteratedCovariantDerivAlong] using hJ.fieldStrength_jetLe i j [] (by simp)) 2
    calc ((M n).localConfiguration (c n) b).fieldStrengthNormSq (𝒜.transition a b x) ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (t₀ ^ 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hF i j
      _ = K := by simp [hK]; ring
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ᶠ n in (l : Filter ι),
      ε < ∫ y in ball (𝒜.chart a p) r, ((M n).localConfiguration (c n) a).fieldStrengthNormSq y) ∧ r < δ ∧
      K * volume.real (ball (𝒜.chart a p) r) < ε :=
    hconc.and ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)).and
      (eventually_mul_volume_real_ball_lt _ K hε))
  obtain ⟨r, hr1, hr2, hr3⟩ := hr.exists
  obtain ⟨n, hn1, hn2⟩ := (hr1.and hbd).exists
  have hsub : ball (𝒜.chart a p) r ⊆ N := (ball_subset_ball hr2.le).trans hδN
  have hint : ‖∫ y in ball (𝒜.chart a p) r, ((M n).localConfiguration (c n) a).fieldStrengthNormSq y‖ ≤
      K * volume.real (ball (𝒜.chart a p) r) :=
    norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [fieldStrengthNormSq_eq_norm_sq]; positivity)]
      exact hn2 y (hsub hy)
  linarith [le_abs_self (∫ y in ball (𝒜.chart a p) r, ((M n).localConfiguration (c n) a).fieldStrengthNormSq y),
    (Real.norm_eq_abs (∫ y in ball (𝒜.chart a p) r, ((M n).localConfiguration (c n) a).fieldStrengthNormSq y)).symm.le]

end ConcentrationAcrossCharts

open ConcentrationAcrossCharts in
theorem globalConcentrationSetFinite_of_transitionCovariance [Fact AtlasPropertiesHold] [Fact FieldEquationTransitionCovariance] : GlobalConcentrationSetFinite := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M' Bn M c hP hfam hloc
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hcfg : ∀ᶠ n in (l : Filter ι), (M n).IsSmoothConfiguration (c n) := hfam.eventually_sameSpin_isSmoothConfiguration.mono fun n h => h.2
  set S : Set X := {p | ∃ a, p ∈ (𝒜.chart a).source ∧
    𝒜.chart a p ∈ concentrationSet (l : Filter ι) (fun n => ((M n).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a)} with hS
  have hall : ∀ {a b : Fin 𝒜.numCharts} {p : X}, p ∈ (𝒜.chart a).source → p ∈ (𝒜.chart b).source →
      𝒜.chart a p ∈ concentrationSet (l : Filter ι) (fun n => ((M n).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a) →
      𝒜.chart b p ∈ concentrationSet (l : Filter ι) (fun n => ((M n).localConfiguration (c n) b).fieldStrengthNormSq) (𝒜.chartTarget b) := by
    intro a b p hpa hpb hconc
    by_contra hnot
    exact chart_not_mem_concentrationSet_of_fieldJetBound hcfg hpa hpb
      ((hloc b).2 (𝒜.chart b p) ⟨(𝒜.chart b).map_source hpb, hnot⟩) hconc
  obtain ⟨K, hK, hcov⟩ := hA.exists_compact_shrinking
  have hfin : S.Finite := by
    refine (Set.finite_iUnion fun b => (((hloc b).1 (K b) (hK b).2 (hK b).1).image
      (𝒜.chart b).symm)).subset ?_
    rintro p ⟨a, hpa, hconc⟩
    obtain ⟨b, hpb, hpK⟩ := hcov p
    exact mem_iUnion.2 ⟨b, ⟨𝒜.chart b p, ⟨interior_subset hpK, hall hpa hpb hconc⟩,
      (𝒜.chart b).left_inv hpb⟩⟩
  refine ⟨hfin.toFinset, fun a => ?_⟩
  rw [hfin.coe_toFinset]
  ext x
  constructor
  · rintro ⟨hx, b, hpb, hconc⟩
    have h := hall hpb ((𝒜.chart a).map_target hx) hconc
    rwa [(𝒜.chart a).right_inv hx] at h
  · intro hx
    refine ⟨hx.1, a, (𝒜.chart a).map_target hx.1, ?_⟩
    rwa [(𝒜.chart a).right_inv hx.1]

instance instFactGlobalConcentrationSetFinite [Fact AtlasPropertiesHold] [Fact FieldEquationTransitionCovariance] : Fact GlobalConcentrationSetFinite :=
  ⟨globalConcentrationSetFinite_of_transitionCovariance⟩

end MonopoleEquations
