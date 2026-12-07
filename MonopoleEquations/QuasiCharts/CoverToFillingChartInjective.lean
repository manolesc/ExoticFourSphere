import MonopoleEquations.QuasiCharts.AdaptedTubeCharts
import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace TubeCoveringMap
open TubeModelGeometry

theorem evenCoordsToComplex_adaptedChartLift (k : ℤ) (l ε β : ℝ) (x : RealFourSpace) : evenCoordsToComplex (adaptedChartLift k l ε β x) = modelCoordinateInv (threeHalvesPowBranch β x) := by
  apply Complex.ext <;> simp [evenCoordsToComplex, adaptedChartLift]

theorem evenCoordsToComplex_coverToFillingChart (l ε : ℝ) (x : RealFourSpace) : evenCoordsToComplex (coverToFillingChart l ε x) = evenCoordsToComplex x := by
  apply Complex.ext <;> simp [evenCoordsToComplex, coverToFillingChart]

theorem coverToFillingChart_mem_fillingDomain_iff (l ε : ℝ) (x : RealFourSpace) : coverToFillingChart l ε x ∈ fillingDomain ↔ x ∈ fillingDomain := by
  show ‖evenCoordsToComplex (coverToFillingChart l ε x)‖ < invTubeRadius ^ 2 ↔ ‖evenCoordsToComplex x‖ < invTubeRadius ^ 2
  rw [evenCoordsToComplex_coverToFillingChart]

theorem norm_threeHalvesPowBranch (hM : BranchedCoverMetricProperties) (β : ℝ) (x : RealFourSpace) : ‖threeHalvesPowBranch β x‖ = ‖evenCoordsToComplex x‖ ^ (3 / 2 : ℝ) := by
  have h1 : ‖Complex.exp (3 / 2 * β * Complex.I)‖ = 1 := by
    have : (3 / 2 * (β : ℂ) * Complex.I) = ((3 / 2 * β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (-β * Complex.I)‖ = 1 := by
    have : (-(β : ℂ) * Complex.I) = ((-β : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  unfold threeHalvesPowBranch
  rw [norm_mul, h1, one_mul, (hM.2.1 _).1, norm_mul, h2, mul_one]

theorem threeHalvesRadius_eq_norm_rpow (hM : BranchedCoverMetricProperties) (x : RealFourSpace) : DeckPeriodicTubeSolutions.threeHalvesRadius x = ‖evenCoordsToComplex x‖ ^ (3 / 2 : ℝ) := by
  unfold DeckPeriodicTubeSolutions.threeHalvesRadius
  rw [(hM.2.1 _).1]
  rfl

theorem norm_modelCoordinate_adaptedChartLift (hM : BranchedCoverMetricProperties) (hB : ModelDataCompatibility) (k : ℤ) (l ε β : ℝ) (x : RealFourSpace) (hx : evenCoordsToComplex x ≠ 0) :
    ‖modelCoordinate (evenCoordsToComplex (adaptedChartLift k l ε β x))‖ = DeckPeriodicTubeSolutions.threeHalvesRadius x ∧ evenCoordsToComplex (adaptedChartLift k l ε β x) ≠ 0 := by
  have hne : threeHalvesPowBranch β x ≠ 0 := by
    intro h
    have := norm_threeHalvesPowBranch hM β x
    rw [h, norm_zero] at this
    have hp : 0 < ‖evenCoordsToComplex x‖ := norm_pos_iff.mpr hx
    have := Real.rpow_pos_of_pos hp (3 / 2 : ℝ)
    linarith
  obtain ⟨_, h2, h3, -⟩ := hB.2.2.2.2.2.2.1 _ hne
  rw [evenCoordsToComplex_adaptedChartLift, h2, norm_threeHalvesPowBranch hM, threeHalvesRadius_eq_norm_rpow hM]
  exact ⟨rfl, h3⟩

theorem norm_modelCoordinate_lt_iff (hZ : IsRadialChange) (z : ℂ) (ρ : ℝ) (hz : z ≠ 0) (hρ : 1 / 4 ≤ ρ) : ‖modelCoordinate z‖ < ρ ↔ ‖z‖ < ρ := by
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hw : ((ρ : ℂ)) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hl : modelCoordinate (ρ : ℂ) = ρ := hZ.eq_self_of_le_norm _ (by rw [hn]; exact hρ)
  have := hZ.norm_lt_iff z (ρ : ℂ) hz hw
  rwa [hl, hn] at this

theorem norm_eq_norm_modelCoordinate_of_quarter_le (hZ : IsRadialChange) (z : ℂ) (hz : z ≠ 0) (h : 1 / 4 ≤ ‖modelCoordinate z‖) : ‖z‖ = ‖modelCoordinate z‖ := by
  by_cases h4 : 1 / 4 ≤ ‖z‖
  · rw [hZ.eq_self_of_le_norm z h4]
  · have := (norm_modelCoordinate_lt_iff hZ z (1 / 4) hz le_rfl).mpr (not_le.mp h4)
    linarith

theorem adaptedChartLift_mem_puncturedTubeDomain (hZ : IsRadialChange) (hM : BranchedCoverMetricProperties) (hB : ModelDataCompatibility) (k : ℤ) (l ε β ρ : ℝ) (x : RealFourSpace)
    (hx : evenCoordsToComplex x ≠ 0) (hs : DeckPeriodicTubeSolutions.threeHalvesRadius x < ρ) (hρ : 1 / 4 ≤ ρ) : adaptedChartLift k l ε β x ∈ puncturedTubeDomain ρ := by
  obtain ⟨h1, h2⟩ := norm_modelCoordinate_adaptedChartLift hM hB k l ε β x hx
  refine ⟨h2, (norm_modelCoordinate_lt_iff hZ _ ρ h2 hρ).mp ?_⟩
  rw [h1]; exact hs

theorem norm_evenCoordsToComplex_lt_of_mem_fillingDomain (x : RealFourSpace) (hx : x ∈ fillingDomain) : ‖evenCoordsToComplex x‖ < 1 / 16 := by
  have : ‖evenCoordsToComplex x‖ < invTubeRadius ^ 2 := hx
  have h : invTubeRadius ^ 2 < 1 / 16 := by norm_num [invTubeRadius]
  linarith

theorem threeHalvesRadius_lt_of_mem_fillingDomain (hM : BranchedCoverMetricProperties) (x : RealFourSpace) (hx : x ∈ fillingDomain) : DeckPeriodicTubeSolutions.threeHalvesRadius x < 1 / 4 := by
  have h := norm_evenCoordsToComplex_lt_of_mem_fillingDomain x hx
  rw [threeHalvesRadius_eq_norm_rpow hM]
  have h0 : 0 ≤ ‖evenCoordsToComplex x‖ := norm_nonneg _
  have : ‖evenCoordsToComplex x‖ ^ (3 / 2 : ℝ) ≤ ‖evenCoordsToComplex x‖ ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' h0 (by linarith) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at this
  linarith

theorem mem_fillingDomain_of_evenCoordsToComplex_eq_zero (x : RealFourSpace) (hx : evenCoordsToComplex x = 0) : x ∈ fillingDomain := by
  show ‖evenCoordsToComplex x‖ < invTubeRadius ^ 2
  rw [hx, norm_zero]; norm_num [invTubeRadius]

theorem coverToFillingChart_injective {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {x y : RealFourSpace} (h : coverToFillingChart l ε x = coverToFillingChart l ε y) : x = y := by
  have h' := congrArg (fun z : RealFourSpace => (z : Fin 4 → ℝ)) h
  simp only [coverToFillingChart] at h'
  ext i
  have := congrFun h' i
  fin_cases i <;> simp at this ⊢ <;> first | exact this | (field_simp at this; linarith)

theorem coverToFillingChart_scaled_eq {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (y : RealFourSpace) :
    coverToFillingChart l ε (WithLp.toLp 2 ![y 0, l * y 1, y 2, ε * y 3]) = y := by
  ext i
  fin_cases i <;> simp [coverToFillingChart] <;> field_simp

theorem evenCoordsToComplex_deckTransform (L : DeckPeriodicTubeSolutions.DeckLattice) (a b : ℤ) (x : RealFourSpace) : evenCoordsToComplex (L.deckTransform a b x) = PlanarFieldEquations.cubeRootOfUnity ^ a * evenCoordsToComplex x := by
  apply Complex.ext <;> simp [evenCoordsToComplex, DeckPeriodicTubeSolutions.DeckLattice.deckTransform, DeckPeriodicTubeSolutions.ofCoords, PlanarFieldEquations.planeComplexCoord]

theorem isAdaptedLocalIsometry_empty {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type} (F : LocalFrameSystem X ι)
    (Ω : Set X) (s : ℝ) (W : Set RealFourSpace) (ψ : RealFourSpace → X) (e : Frame) (h : F.IsAdaptedLocalIsometry Ω s W ψ e) : F.IsAdaptedLocalIsometry ∅ s W ψ e := by
  refine ⟨h.1, fun u hu => ?_⟩
  obtain ⟨i, v, hv, φ, h1, h2, h3, h4⟩ := h.2 u hu
  exact ⟨i, v, hv, φ, h1, h2, h3, fun s => ⟨(h4 s).1, (h4 s).2.1, fun h => absurd h (Set.notMem_empty _)⟩⟩

end TubeCoveringMap
end MonopoleEquations
