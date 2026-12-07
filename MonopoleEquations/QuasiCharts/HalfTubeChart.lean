import MonopoleEquations.QuasiCharts.AdaptedTubeCharts
import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal Manifold
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace HalfTubeChart

theorem continuous_evenCoordsToComplex : Continuous evenCoordsToComplex := by
  have h : Continuous fun x : RealFourSpace => ((x 0, x 2) : ℝ × ℝ) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

theorem isOpen_halfPuncturedTubeDomain (ρ : ℝ) : IsOpen (halfPuncturedTubeDomain ρ) := by
  have h1 : IsOpen {x : RealFourSpace | evenCoordsToComplex x ≠ 0} := isOpen_ne_fun continuous_evenCoordsToComplex continuous_const
  have h2 : IsOpen {x : RealFourSpace | ‖evenCoordsToComplex x‖ < ρ} := isOpen_lt continuous_evenCoordsToComplex.norm continuous_const
  have h3 : IsOpen {x : RealFourSpace | -(invTubeRadius / 2) < x 2} := isOpen_lt continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem halfPuncturedTubeDomain_mono {ρ Rm : ℝ} (h : ρ ≤ Rm) : halfPuncturedTubeDomain ρ ⊆ halfPuncturedTubeDomain Rm :=
  fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2.1 h, hx.2.2⟩

theorem evenCoordsToComplex_negPlaneInvolution (w : RealFourSpace) : evenCoordsToComplex (negPlaneInvolution w) = -evenCoordsToComplex w := by
  apply Complex.ext <;> simp [evenCoordsToComplex, negPlaneInvolution]

theorem negPlaneInvolution_apply_two (w : RealFourSpace) : negPlaneInvolution w 2 = -w 2 := by
  simp [negPlaneInvolution]

theorem invTubeRadius_pos : 0 < invTubeRadius := by norm_num [invTubeRadius]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] {ι : Type}

theorem halfAdaptedTubeCharts_of_radius_le [Fact LinkEquivalenceAdaptedLocalIsometryProperties] {F : LocalFrameSystem X ι} {Ω : Set X} {s : ℝ} {k : ℤ} {l ε Rm ρ : ℝ} {πH πC : RealFourSpace → X}
    (hρ : ρ ≤ Rm) (h : HalfAdaptedTubeCharts F Ω s k l ε Rm πH πC) : HalfAdaptedTubeCharts F Ω s k l ε ρ πH πC where
  adapted_isAdaptedLocalIsometry := (@Fact.out LinkEquivalenceAdaptedLocalIsometryProperties _ X _ _ _ ι F Ω).2.2.2.2.2.1 s _ _ _ _ h.adapted_isAdaptedLocalIsometry (isOpen_halfPuncturedTubeDomain ρ) (halfPuncturedTubeDomain_mono hρ)
  filling_isAdaptedLocalIsometry := h.filling_isAdaptedLocalIsometry
  adapted_eq_iff := fun x hx x' hx' => h.adapted_eq_iff x (halfPuncturedTubeDomain_mono hρ hx) x' (halfPuncturedTubeDomain_mono hρ hx')
  filling_eq_iff := h.filling_eq_iff
  filling_eq_adapted_iff := fun y hy x hx => h.filling_eq_adapted_iff y hy x (halfPuncturedTubeDomain_mono hρ hx)
  adapted_mem_of_one_lt_norm := fun x hx => h.adapted_mem_of_one_lt_norm x (halfPuncturedTubeDomain_mono hρ hx)
end

end HalfTubeChart
open HalfTubeChart

theorem existsTubeChartOfHalfTube_holds [Fact HalfTubeChartsExtend] [Fact ExistsTubeCoveringChart] [Fact TubeCoveringProperties] [Fact SectorLiftProperties] [Fact ModelDataCompatibility]
    [Fact LinkEquivalenceAdaptedLocalIsometryProperties] : ExistsTubeChartOfHalfTube := by
  intro X _ _ _ _ _ ι F Ω 𝒜 B M s k l ε Rm πH πC hR hs hk hl hε hRm hH ρ hρ1 hρRm
  have hH' : HalfAdaptedTubeCharts F Ω s k l ε ρ πH πC := halfAdaptedTubeCharts_of_radius_le hρRm hH
  obtain ⟨hLong, himg⟩ := (@Fact.out HalfTubeChartsExtend _) F Ω s k l ε ρ πH πC hl hε hH'
  obtain ⟨hpz, -, -, -, -, -, -, hLat, -⟩ := @Fact.out ModelDataCompatibility _
  obtain ⟨L, hL, harea, hmesh⟩ := hLat k l ε hk hl hε
  obtain ⟨T, hT⟩ := (@Fact.out ExistsTubeCoveringChart _) F Ω M s k l ε ρ (extendByInvolution πH) πC L hR hs hk hl hε hρ1 hL hLong
  obtain ⟨-, -, hsec, hz, himg2⟩ :=
    (@Fact.out TubeCoveringProperties _) F Ω s k l ε ρ (extendByInvolution πH) πC L hk hl hε hρ1 hL hLong
  refine ⟨L, T, harea, hmesh, ?_, ?_⟩
  · rw [hT, himg2 ρ (by linarith) le_rfl, himg ρ le_rfl]
  · intro x hx
    by_cases h0 : evenCoordsToComplex x = 0
    · left
      refine ⟨?_, by rw [hT]; exact hz x h0⟩
      have h0' : PlanarFieldEquations.planeComplexCoord x = 0 := by rw [← hpz]; exact h0
      have : DeckPeriodicTubeSolutions.threeHalvesRadius x = 0 := by
        simp [DeckPeriodicTubeSolutions.threeHalvesRadius, PlanarFieldEquations.threeHalvesPow, h0']
      rw [this]; norm_num
    · right
      have hxs := ((@Fact.out SectorLiftProperties _) k l ε hk hl hε).2.1 x h0
      obtain ⟨hw, hev, h1, h2⟩ := hsec (Complex.arg (evenCoordsToComplex x)) x ⟨hx, hxs.1⟩
      have hψ : T.coveringMap x = extendByInvolution πH (adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) x) := by
        rw [hT]; exact hev.self_of_nhds
      generalize adaptedChartLift k l ε (Complex.arg (evenCoordsToComplex x)) x = w at hw hψ h1 h2
      by_cases hw2 : 0 ≤ w 2
      · refine ⟨w, ⟨hw.1, hw.2, ?_⟩, hw2, ?_, h1, h2⟩
        · have := invTubeRadius_pos; linarith
        · rw [hψ]; simp [TubeModelGeometry.extendByInvolution, hw2]
      · have hw2' : w 2 < 0 := not_le.mp hw2
        refine ⟨negPlaneInvolution w, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · rw [evenCoordsToComplex_negPlaneInvolution]; exact neg_ne_zero.mpr hw.1
        · rw [evenCoordsToComplex_negPlaneInvolution, norm_neg]; exact hw.2
        · rw [negPlaneInvolution_apply_two]; have := invTubeRadius_pos; linarith
        · rw [negPlaneInvolution_apply_two]; linarith
        · rw [hψ]; simp [TubeModelGeometry.extendByInvolution, hw2]
        · rw [evenCoordsToComplex_negPlaneInvolution, norm_neg]; exact h1
        · rw [evenCoordsToComplex_negPlaneInvolution, norm_neg]; exact h2

instance instFactHalfTubeCoveringChart
    [Fact HalfTubeChartsExtend] [Fact ExistsTubeCoveringChart] [Fact TubeCoveringProperties] [Fact SectorLiftProperties] [Fact ModelDataCompatibility] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] :
    Fact ExistsTubeChartOfHalfTube := ⟨existsTubeChartOfHalfTube_holds⟩

end TubeModelGeometry
end MonopoleEquations
