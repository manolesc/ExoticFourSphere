import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentIntegralContinuity

theorem tendsto_integral_of_rescaled_convergence (hU : TendstoIntegralOfContinuousConvergence) {ι Θ E S : Type} [TopologicalSpace Θ] [T2Space Θ] [SecondCountableTopology Θ]
    [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Fintype S] (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] (l : Ultrafilter ι)
    (K G : Set Θ) (hK : IsCompact K) (hG : IsOpen G) (hKG : μ (K \ G) = 0) (ok : S → Prop)
    (f : ι → Θ → E) (f₀ : S → Θ → E) (Φ : S → ι → Θ → Θ) (c : S → ι → ℝ) (Reg : S → ι → Set Θ)
    (hc : ∀ s, ContinuousOn (f₀ s) K) (h0 : ∀ s, ∀ᵐ θ ∂μ, θ ∉ K → f₀ s θ = 0)
    (hbad : ∀ s, ¬ ok s → ∀ θ, f₀ s θ = 0)
    (hint : ∀ᶠ n in (l : Filter ι), Integrable (f n) μ)
    (hΦ : ∀ s, ok s → ∀ᶠ n in (l : Filter ι), 0 < c s n ∧ MeasurableSet (Reg s n) ∧
      MeasurePreserving (Φ s n) ((c s n).toNNReal • μ) μ ∧ Φ s n ⁻¹' Reg s n = K)
    (hdis : ∀ s s', ok s → ok s' → s ≠ s' → ∀ᶠ n in (l : Filter ι), Disjoint (Reg s n) (Reg s' n))
    (hcov : ∀ᶠ n in (l : Filter ι), ∀ᵐ θ ∂μ, f n θ ≠ 0 → ∃ s, ok s ∧ θ ∈ Reg s n)
    (hbd : ∀ s, ok s → ∃ C, ∀ᶠ n in (l : Filter ι), ∀ θ ∈ K, ‖c s n • f n (Φ s n θ)‖ ≤ C)
    (hcv : ∀ s, ok s → ∀ (θ : ι → Θ) (θ₀ : Θ), θ₀ ∈ K ∩ G → (∀ n, θ n ∈ K) → Tendsto θ l (𝓝 θ₀) →
      Tendsto (fun n => c s n • f n (Φ s n (θ n))) l (𝓝 (f₀ s θ₀))) :
    Tendsto (fun n => ∫ θ, f n θ ∂μ) l (𝓝 (∑ s, ∫ θ, f₀ s θ ∂μ)) := by
  classical
  have e1 : ∑ s, ∫ θ, f₀ s θ ∂μ = ∑ s ∈ Finset.univ.filter ok, ∫ θ in K, f₀ s θ ∂μ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with h
    · exact (setIntegral_eq_integral_of_ae_compl_eq_zero (h0 s)).symm
    · simp [hbad s h]
  rw [e1]
  have hΦ' : ∀ᶠ n in (l : Filter ι), ∀ s, ok s → 0 < c s n ∧ MeasurableSet (Reg s n) ∧
      MeasurePreserving (Φ s n) ((c s n).toNNReal • μ) μ ∧ Φ s n ⁻¹' Reg s n = K := by
    refine eventually_all.2 fun s => ?_
    by_cases h : ok s
    · exact (hΦ s h).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h' => absurd h' h
  have hd' : ∀ᶠ n in (l : Filter ι), ∀ s s', ok s → ok s' → s ≠ s' → Disjoint (Reg s n) (Reg s' n) := by
    refine eventually_all.2 fun s => eventually_all.2 fun s' => ?_
    by_cases h : ok s ∧ ok s' ∧ s ≠ s'
    · exact (hdis s s' h.1 h.2.1 h.2.2).mono fun n hn _ _ _ => hn
    · exact Eventually.of_forall fun n h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have lim : Tendsto (fun n => ∑ s ∈ Finset.univ.filter ok, ∫ θ in K, c s n • f n (Φ s n θ) ∂μ) l
      (𝓝 (∑ s ∈ Finset.univ.filter ok, ∫ θ in K, f₀ s θ ∂μ)) := by
    refine tendsto_finsetSum _ fun s hs => ?_
    have hs : ok s := (Finset.mem_filter.1 hs).2
    obtain ⟨C, hC⟩ := hbd s hs
    refine hU ι Θ E μ l K G (fun n θ => c s n • f n (Φ s n θ)) (f₀ s) C hK hG hKG
      ((hc s).mono inter_subset_left) ?_ (hcv s hs)
    filter_upwards [hC, hΦ s hs, hint] with n h1 h2 h3
    refine ⟨AEStronglyMeasurable.restrict (AEStronglyMeasurable.const_smul ?_ (c s n)), h1⟩
    have h4 := h3.aestronglyMeasurable.comp_measurePreserving h2.2.2.1
    refine h4.mono_ac ?_
    refine Measure.absolutelyContinuous_smul (c := ((c s n).toNNReal : ℝ≥0∞)) ?_
    simpa using h2.1
  refine lim.congr' ?_
  filter_upwards [hΦ', hd', hcov, hint] with n h1 h2 h3 h4
  have e2 : ∫ θ, f n θ ∂μ = ∫ θ in ⋃ s ∈ Finset.univ.filter ok, Reg s n, f n θ ∂μ := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    filter_upwards [h3] with θ hθ hn
    by_contra h
    obtain ⟨s, hs, hs'⟩ := hθ h
    exact hn (mem_iUnion₂.2 ⟨s, by simp [hs], hs'⟩)
  rw [e2, integral_biUnion_finset _ (fun s hs => (h1 s (Finset.mem_filter.1 hs).2).2.1)
    (fun s hs s' hs' h => h2 s s' (by simpa using hs) (by simpa using hs') h)
    (fun s _ => h4.integrableOn)]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨p1, p2, p3, p4⟩ := h1 s (Finset.mem_filter.1 hs).2
  have := setIntegral_map (μ := (c s n).toNNReal • μ) (g := Φ s n) (f := f n) p2
    (by rw [p3.map_eq]; exact h4.aestronglyMeasurable) p3.measurable.aemeasurable
  rw [p3.map_eq, p4, Measure.restrict_smul, integral_smul_nnreal_measure] at this
  rw [this, integral_smul, NNReal.smul_def, Real.coe_toNNReal _ p1.le]

theorem pi_smul_eq_prod_smul {I α : Type} [Fintype I] [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] (c : I → ℝ≥0) :
    Measure.pi (fun i => c i • ν) = (∏ i, c i) • Measure.pi fun _ : I => ν := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib,
    ENNReal.coe_finset_prod]

variable {r s : ℕ}
open Classical in
def measurableUnitaryGauge (g : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace) : GaugeGroup r s :=
  if h : ∃ ρ > 0, IsSmoothUnitaryOn g (ball y ρ) then ⟨g y, h.choose_spec.2.mem_unitary y (mem_ball_self h.choose_spec.1)⟩
  else 1

theorem exists_isSmoothUnitaryOn_ball_of_mem {g : RealFourSpace → GaugeAmbientAlgebra r s} {x y : RealFourSpace} {ρ : ℝ} (h : IsSmoothUnitaryOn g (ball x ρ)) (hy : y ∈ ball x ρ) :
    ∃ ρ > 0, IsSmoothUnitaryOn g (ball y ρ) := by
  obtain ⟨ε, hε, h'⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
  exact ⟨ε, hε, h.contDiffOn.mono h', fun w hw => h.mem_unitary w (h' hw)⟩

theorem measurable_measurableUnitaryGauge (g : RealFourSpace → GaugeAmbientAlgebra r s) : Measurable (measurableUnitaryGauge g) := by
  classical
  set O : Set RealFourSpace := {y | ∃ ρ > 0, IsSmoothUnitaryOn g (ball y ρ)}
  have hO : IsOpen O := Metric.isOpen_iff.2 fun x ⟨ρ, hρ, h⟩ => ⟨ρ, hρ, fun y hy => exists_isSmoothUnitaryOn_ball_of_mem h hy⟩
  have h1 : ContinuousOn (measurableUnitaryGauge g) O := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := g) ?_ fun y hy => ?_
    · rintro y ⟨ρ, hρ, h⟩
      exact (h.contDiffOn.continuousOn.continuousAt (ball_mem_nhds y hρ)).continuousWithinAt
    · have hy : ∃ ρ > 0, IsSmoothUnitaryOn g (ball y ρ) := hy
      simp only [Function.comp, measurableUnitaryGauge, dif_pos hy]
  have h2 : ContinuousOn (measurableUnitaryGauge g) Oᶜ := by
    refine ContinuousOn.congr (f := fun _ => 1) continuousOn_const fun y hy => ?_
    have hy : ¬ ∃ ρ > 0, IsSmoothUnitaryOn g (ball y ρ) := hy
    simp only [measurableUnitaryGauge, dif_neg hy]
  have := h1.measurable_piecewise h2 hO.measurableSet
  rwa [Set.piecewise_same] at this

theorem tendsto_mul_measurableUnitaryGauge_inv_mul {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (h : EventuallyUnitaryLocally l g U)
    {y : ι → RealFourSpace} {y₀ : RealFourSpace} (h0 : y₀ ∈ U) (hy : Tendsto y l (𝓝 y₀)) {γ : ι → GaugeGroup r s} {γ₀ : GaugeGroup r s}
    (hγ : Tendsto γ l (𝓝 γ₀)) :
    Tendsto (fun n => g n (y n) * ((measurableUnitaryGauge (g n) (y n))⁻¹ * γ n).1) l (𝓝 γ₀.1) := by
  obtain ⟨ρ, hρ, h⟩ := h y₀ h0
  refine ((continuous_subtype_val.tendsto γ₀).comp hγ).congr' ?_
  filter_upwards [h, hy (ball_mem_nhds y₀ hρ)] with n h1 h2
  have h3 := exists_isSmoothUnitaryOn_ball_of_mem h1 h2
  have : g n (y n) = (measurableUnitaryGauge (g n) (y n)).1 := by simp only [measurableUnitaryGauge, dif_pos h3]
  rw [this, ← MulMemClass.coe_mul, mul_inv_cancel_left]; rfl

def unionLinesThroughPairs (F : Set RealFourSpace) : Set RealFourSpace := ⋃ p ∈ F, ⋃ q ∈ F, (line[ℝ, p, q] : Set RealFourSpace)
theorem isClosed_unionLinesThroughPairs {F : Set RealFourSpace} (hF : F.Finite) : IsClosed (unionLinesThroughPairs F) :=
  hF.isClosed_biUnion fun _ _ => hF.isClosed_biUnion fun _ _ =>
    AffineSubspace.closed_of_finiteDimensional _
theorem volume_unionLinesThroughPairs {F : Set RealFourSpace} (hF : F.Finite) : volume (unionLinesThroughPairs F) = 0 := by
  refine (measure_biUnion_null_iff hF.countable).2 fun p _ =>
    (measure_biUnion_null_iff hF.countable).2 fun q _ => Measure.addHaar_affineSubspace _ _ fun h => ?_
  have h1 : Module.finrank ℝ (line[ℝ, p, q]).direction ≤ 1 := by
    rw [direction_affineSpan]; exact (collinear_iff_finrank_le_one).1 (collinear_pair ℝ p q)
  rw [h, AffineSubspace.direction_top, finrank_top] at h1
  simp at h1
theorem subset_unionLinesThroughPairs {F : Set RealFourSpace} : F ⊆ unionLinesThroughPairs F := fun p hp =>
  mem_iUnion₂.2 ⟨p, hp, mem_iUnion₂.2 ⟨p, hp, left_mem_affineSpan_pair ℝ p p⟩⟩
theorem eq_of_mem_segment_of_not_mem_unionLinesThroughPairs {F : Set RealFourSpace} {y p w : RealFourSpace} (hy : y ∉ unionLinesThroughPairs F) (hp : p ∈ F) (hw : w ∈ F)
    (h : w ∈ segment ℝ y p) : w = p := by
  by_contra hne
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_add] at hab
    simp [hab] at hne
  refine hy (mem_iUnion₂.2 ⟨p, hp, mem_iUnion₂.2 ⟨_, hw, ?_⟩⟩)
  have : y = AffineMap.lineMap (k := ℝ) p (a • y + b • p) a⁻¹ := by
    have hb : b = 1 - a := by linarith
    rw [AffineMap.lineMap_apply, hb]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [show a • y + (1 - a) • p - p = a • (y - p) by module, smul_smul, inv_mul_cancel₀ ha0]; simp
  have h2 := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) a⁻¹ p (a • y + b • p)
  rw [← this] at h2
  exact h2

end MonopoleEquations.MomentIntegralContinuity
