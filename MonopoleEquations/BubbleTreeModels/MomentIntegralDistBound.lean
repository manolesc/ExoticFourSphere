import MonopoleEquations.BubbleTreeModels.MomentWeightIntegrability
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem time_sub_bound_of_dist_controlled {d : ℕ} {D : Set (StandardInnerSpace d)} {N k : ℕ} {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V N} {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V N}
    {n : ℕ} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s} {Cf : ℝ≥0}
    (h : LipschitzOnWith Cf (fun x => ((z x).time, (z x).spinorParameter, (z x).curvatureParameter, fun j => (χ0 x j).2, att x,
      fun v => (vx x v).energy)) D) {x x₀ : StandardInnerSpace d} (hx : x ∈ D) (hx₀ : x₀ ∈ D) (h1 : dist x x₀ < 1) :
    |(z x).time| ≤ |(z x₀).time| + Cf := by
  have e := h.dist_le_mul x hx x₀ hx₀
  rw [Prod.dist_eq] at e
  have e2 : |(z x).time - (z x₀).time| ≤ Cf := by
    rw [← Real.dist_eq]
    refine (le_max_left _ _).trans (e.trans ?_)
    nlinarith [Cf.2, dist_nonneg (x := x) (y := x₀)]
  have := abs_sub_abs_le_abs_sub (z x).time (z x₀).time
  linarith

theorem exists_dist_integral_weight_smul_moments_le (hB : GaugeEquivalentOffFinite B B) (hS : StandingHypotheses 𝒟) (hTC : ContinuousWeightDensityOnTree) (hCB : SampleFunctionalsBounded) (hH : ExistsInvariantMeasuresAndCutoffs) (h1 : WeightSupportLocallyUniformlyCompact)
    (h2 : WeightLocallyDistControlled) (h3 : MomentCoordinateLocallyDistBounded) (h4 : SampleFunctionalLocallyDistControlled) (p : ThickeningChoice 𝒜 r s V) {ε₀ : ℝ} (hε : 0 < ε₀) {k : ℕ} (C : ChartCutoffs 𝒜)
    (H : InvariantProbabilityMeasures r s) {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite} {n : ℕ} {par : Fin n → Option (Fin n)}
    {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s} {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X}
    {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s} {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords}
    {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V} (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    (α : MomentFunctionalIndex 𝒜 r s V p.numWords) (as : Fin α.shape.numNodes → Option (Fin n)) :
    ∃ U ∈ 𝓝[D] x₀, ∃ L : ℝ, ∀ x ∈ U, ∀ x' ∈ U,
      dist (∫ θ, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weight 𝒟.metric C ε₀ α as θ •
          FrameSamples.moments α.momentOrder ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).samples 𝒟.metric C α as θ) ∂(α.shape.parameterMeasure H))
        (∫ θ, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').weight 𝒟.metric C ε₀ α as θ •
          FrameSamples.moments α.momentOrder ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').samples 𝒟.metric C α as θ) ∂(α.shape.parameterMeasure H)) ≤
        L * dist x x' := by
  haveI := (hH.1 r s).2.2
  haveI := (hH.1 1 0).2.2
  set T := treeAt p.numWords k B₀ par ch z pt att vx χ0 χv with hT
  obtain ⟨U1, hU1, K, hKc, hKp, hKs⟩ := h1 r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att vx χ0 χv
    hε hF hadm x₀ hx₀ α.shape α.well_formed.1 as
  obtain ⟨U2, hU2, Lw, hLw⟩ := h2 r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att vx χ0 χv
    hε hF hadm x₀ hx₀ α.shape α.well_formed.1 as K hKc hKp
  choose U3 hU3 Lc hLc using fun j : Fin α.numCoordinates => h3 r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att
    vx χ0 χv hε hF hadm x₀ hx₀ α.shape α.well_formed.1 as (α.coordinate j) (α.well_formed.2.1 j) K hKc hKp
  choose U4 hU4 Lq hLq using fun q : Fin k × Fin α.numSampleFunctionals => h4 r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z
    pt att vx χ0 χv hε hF hadm x₀ hx₀ α.shape α.well_formed.1 as q.1 (α.sampleFunctional q.2) (α.well_formed.2.2.2.2 q.2) K hKc hKp
  obtain ⟨Cf, hCf⟩ := hF.exists_dist_le_mul_dist_finiteData
  choose bc hbc using fun l : Fin α.numSampleFunctionals =>
    hCB r s V X P 𝒜 B hB 𝒟 hS p C α.shape (α.sampleFunctional l) (|(z x₀).time| + Cf) (α.well_formed.2.2.2.2 l)
  obtain ⟨-, hwc, -, -⟩ := hTC r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C (T x₀) hε (hadm x₀ hx₀) α.shape α.well_formed.1 as
  obtain ⟨M0, hM0⟩ := hKc.exists_bound_of_continuousOn (hwc.mono hKp)
  obtain ⟨CΨ, hC0, hΨl, hΨb⟩ := exists_abs_sub_le_and_abs_le_of_isSmoothTestFunction α.well_formed.2.2.1
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_moments_sub_le k α.numSampleFunctionals α.momentOrder (∑ q : Fin k × Fin α.numSampleFunctionals, bc q.2)
  obtain ⟨Bp, hBp0, hBp⟩ := exists_norm_moments_le k α.numSampleFunctionals α.momentOrder (∑ q : Fin k × Fin α.numSampleFunctionals, bc q.2)
  set U := U1 ∩ U2 ∩ (⋂ j, U3 j) ∩ (⋂ q, U4 q) ∩ (D ∩ ball x₀ 1) with hUdef
  have hU : U ∈ 𝓝[D] x₀ :=
    inter_mem (inter_mem (inter_mem (inter_mem hU1 hU2) (iInter_mem.2 hU3)) (iInter_mem.2 hU4))
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos)))
  have x0U2 : x₀ ∈ U2 := mem_of_mem_nhdsWithin hx₀ hU2
  set LcS := ∑ j, max (Lc j) 0
  set LqS := ∑ q, max (Lq q) 0
  set Lt := max Lw 0 + CΨ * Bp * LcS + CΨ * Cp * LqS
  set Mt := max (|M0| + max Lw 0) (CΨ * Bp)
  refine ⟨U, hU, 2 * Mt * Lt * (α.shape.parameterMeasure H).real K, ?_⟩
  refine dist_integral_le_mul_measure_of_support _ _ U K hKc.measurableSet hKc.measure_lt_top (2 * Mt * Lt) ?_ ?_ ?_
  · intro x hx
    exact integrable_weight_smul_moments hB hS hTC hCB hH p hε C H (T x) (hadm x hx.2.1) α as hKc hKp
      (fun θ hθ hw => hKs x hx.1.1.1.1 θ hθ hw)
  · intro x hx
    filter_upwards [ae_scale_pos H α.shape] with θ hθ hK
    have : (T x).weightDensity 𝒟.metric C α.shape as θ ε₀ = 0 := by
      by_contra hw; exact hK (hKs x hx.1.1.1.1 θ hθ hw)
    simp only [BubbleTree.weight]
    rw [this, zero_mul, zero_smul]
  · intro x hx x' hx' θ hθ
    obtain ⟨⟨⟨⟨-, hx2⟩, hx3⟩, hx4⟩, hxD, hxb⟩ := hx
    rw [mem_iInter] at hx3 hx4
    obtain ⟨⟨⟨⟨-, hx2'⟩, hx3'⟩, hx4'⟩, hxD', hxb'⟩ := hx'
    rw [mem_iInter] at hx3' hx4'
    have hd := dist_nonneg (x := x) (y := x')
    have mx : ∀ {a b : ℝ}, a ≤ b * dist x x' → a ≤ max b 0 * dist x x' := fun h =>
      h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
    have hY : ∀ y ∈ D, dist y x₀ < 1 → (T y).weightDensity 𝒟.metric C α.shape as θ ε₀ ≠ 0 →
        ‖(T y).samples 𝒟.metric C α as θ‖ ≤ ∑ q : Fin k × Fin α.numSampleFunctionals, bc q.2 := fun y hy hyb hw =>
      norm_samples_le_sum_of_abs_evalSampleFunctional_le (T y) 𝒟.metric C α as θ bc fun j l =>
        hbc l ε₀ k (T y) (hadm y hy) (time_sub_bound_of_dist_controlled hCf hy hx₀ hyb) as θ j (hKp θ hθ) hw
    refine norm_smul_moments_sub_le hΨl hΨb hCp hBp hC0 hBp0 (le_max_right _ _) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => le_max_right _ _) hCp0 hd (mx (hLw x hx2 x' hx2' θ hθ)) ?_
      (hY x hxD (mem_ball.1 hxb)) (hY x' hxD' (mem_ball.1 hxb')) ?_ ?_
    · have e := hLw x' hx2' x₀ x0U2 θ hθ
      have e2 : ‖(T x₀).weightDensity 𝒟.metric C α.shape as θ ε₀‖ ≤ M0 := hM0 θ hθ
      rw [Real.norm_eq_abs] at e2
      have e3 : Lw * dist x' x₀ ≤ max Lw 0 := by
        have := mem_ball.1 hxb'
        nlinarith [le_max_left Lw 0, le_max_right Lw 0, dist_nonneg (x := x') (y := x₀)]
      have := abs_sub_abs_le_abs_sub ((T x').weightDensity 𝒟.metric C α.shape as θ ε₀) ((T x₀).weightDensity 𝒟.metric C α.shape as θ ε₀)
      linarith [le_abs_self M0]
    · intro hw hw'
      refine (norm_le_sum_abs_coord _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mx (hLc j x (hx3 j) x' (hx3' j) θ hθ hw hw')
    · intro hw hw'
      refine (norm_le_sum_abs_coord _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun q _ => mx (hLq q x (hx4 q) x' (hx4' q) θ hθ hw hw')

end MonopoleEquations.MomentDistControlledDependence
