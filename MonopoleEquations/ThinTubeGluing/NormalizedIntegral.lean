import MonopoleEquations.ThinTubeGluing.CouplingBoostFactor
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CutoffEnergyEstimate
open ChartIndependentLocalBounds

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem globalize_localize_mul (u : X → ℝ) (w : 𝒜.LocalFamily ℝ) (p : X) :
    𝒜.globalize (fun a x => 𝒜.localize u a x * w a x) p = u p * 𝒜.globalize w p := by
  show u ((𝒜.chart (𝒜.chartIndex p)).symm (𝒜.chart (𝒜.chartIndex p) p)) * _ = _
  rw [(𝒜.chart (𝒜.chartIndex p)).left_inv (𝒜.exists_mem_chart_source p).choose_spec]; rfl

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

end

theorem measurableSet_fundamentalCell_inter_annulus [Fact CoverCoordinateDeckProperties] (L : DeckLattice) (ρ₁ ρ₂ : ℝ) :
    MeasurableSet (L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}) := by
  obtain ⟨-, -, -, hsR, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨-, -, -, -, -, -, -, -, hcell, -⟩ := hL L
  exact hcell.inter ((measurableSet_le measurable_const hsR.measurable).inter
    (measurableSet_lt hsR.measurable measurable_const))

theorem volumeDensity_complexCoord_pos [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) : 0 < branchedCoverMetric.volumeDensity (planeComplexCoord x) := ((Fact.out : CoverCoordinateDeckProperties).2.1 x).2

theorem deckLattice_area_pos [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : 0 < L.area := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (hL L).1

theorem normalizedIntegral_congr [Fact CoverCoordinateDeckProperties] (L : DeckLattice) {ρ₁ ρ₂ : ℝ} {f g : RealFourSpace → ℝ}
    (h : ∀ x, ρ₁ ≤ threeHalvesRadius x → threeHalvesRadius x < ρ₂ → f x = g x) : L.normalizedIntegral ρ₁ ρ₂ f = L.normalizedIntegral ρ₁ ρ₂ g := by
  unfold DeckLattice.normalizedIntegral
  congr 1
  exact setIntegral_congr_fun (measurableSet_fundamentalCell_inter_annulus L ρ₁ ρ₂) fun x hx => by rw [h x hx.2.1 hx.2.2]

theorem normalizedIntegral_mono [Fact CoverCoordinateDeckProperties] (L : DeckLattice) {ρ₁ ρ₂ : ℝ} {f g : RealFourSpace → ℝ}
    (hf0 : ∀ x, ρ₁ ≤ threeHalvesRadius x → threeHalvesRadius x < ρ₂ → 0 ≤ f x)
    (hg : IntegrableOn (fun x => g x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}))
    (hfg : ∀ x, ρ₁ ≤ threeHalvesRadius x → threeHalvesRadius x < ρ₂ → f x ≤ g x) : L.normalizedIntegral ρ₁ ρ₂ f ≤ L.normalizedIntegral ρ₁ ρ₂ g := by
  unfold DeckLattice.normalizedIntegral
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (deckLattice_area_pos L).le)
  refine integral_mono_of_nonneg (ae_restrict_of_forall_mem (measurableSet_fundamentalCell_inter_annulus L ρ₁ ρ₂) fun x hx => ?_) hg
    (ae_restrict_of_forall_mem (measurableSet_fundamentalCell_inter_annulus L ρ₁ ρ₂) fun x hx => ?_)
  · exact mul_nonneg (hf0 x hx.2.1 hx.2.2) (volumeDensity_complexCoord_pos x).le
  · exact mul_le_mul_of_nonneg_right (hfg x hx.2.1 hx.2.2) (volumeDensity_complexCoord_pos x).le

theorem normalizedIntegral_const_mul (L : DeckLattice) (ρ₁ ρ₂ c : ℝ) (g : RealFourSpace → ℝ) :
    L.normalizedIntegral ρ₁ ρ₂ (fun x => c * g x) = c * L.normalizedIntegral ρ₁ ρ₂ g := by
  unfold DeckLattice.normalizedIntegral
  simp_rw [mul_assoc]
  rw [integral_const_mul]; ring

end CutoffEnergyEstimate
end MonopoleEquations
