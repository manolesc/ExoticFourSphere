import MonopoleEquations.ThinTubeGluing.RadiusCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace CutoffEnergyEstimate
open ChartIndependentLocalBounds

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

def boostFactor (S : ConformalStructureData B) (R l : ℝ) : X → ℝ := fun p => 1 + (l - 1) * smoothStepUp (R - 4) (S.depth p)

theorem quarterComplexGradient_eq_zero_of_eventuallyConst {S : ConformalStructureData B} {p : X} (hf : S.conformalFactor =ᶠ[𝓝 p] fun _ => S.conformalFactor p) (a : Fin 𝒜.numCharts) {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (hp : (𝒜.chart a).symm x = p) : quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x = 0 := by
  have ht : Tendsto (𝒜.chart a).symm (𝓝 x) (𝓝 p) := hp ▸ (𝒜.chart a).continuousAt_symm hx
  have hg : 𝒜.localize S.conformalFactor a =ᶠ[𝓝 x] fun _ => S.conformalFactor p := hf.comp_tendsto ht
  have hd : fderiv ℝ (𝒜.localize S.conformalFactor a) x = 0 := by rw [hg.fderiv_eq]; simp
  have h0 : (WithLp.toLp 2 fun _ : Fin 4 => (0 : ℝ)) = 0 := by ext i; simp
  simp [quarterComplexGradient, Frame.scaledComplexGradient, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hd, h0, complexStructure]

theorem contMDiff_boostFactor {S : ConformalStructureData B} {Ω : Set X} [IsManifold (𝓡 4) ∞ X] (h : S.Admissible Ω) (R l : ℝ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (boostFactor S R l) :=
  contMDiff_const.add (contMDiff_const.mul ((contDiff_smoothStepUp (R - 4)).contMDiff.comp h.contMDiff_depth))

theorem one_le_boostFactor (S : ConformalStructureData B) {R l : ℝ} (hl : 1 ≤ l) (p : X) : 1 ≤ boostFactor S R l p := by
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ l - 1) (smoothStepUp_nonneg (R - 4) (S.depth p))
  simp only [boostFactor]; linarith

theorem boostFactor_eq_one_of_depth_le (S : ConformalStructureData B) {R l : ℝ} {p : X} (hp : S.depth p ≤ R - 4 - 1 / 4) : boostFactor S R l p = 1 := by
  simp only [boostFactor]; rw [smoothStepUp_eq_zero_of_le hp]; ring

theorem boostFactor_eq_of_le_depth (S : ConformalStructureData B) {R l : ℝ} {p : X} (hp : R - 4 ≤ S.depth p) : boostFactor S R l p = l := by
  simp only [boostFactor]; rw [smoothStepUp_eq_one_of_le hp]; ring

theorem isCouplingBoost_boostFactor [IsManifold (𝓡 4) ∞ X] {S : ConformalStructureData B} {Ω : Set X} (h : S.Admissible Ω) {j R K₁ l Lb : ℝ}
    (hR : j + 10 ≤ R) (hl : 1 ≤ l) (hKl : |K₁| * Lb ≤ l)
    (hQ : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | R - 3 ≤ S.depth p} a, 1 + ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ^ 2 +
      ‖(S.metric.frame a).connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ≤ Lb) :
    S.IsCouplingBoost (boostFactor S R l) j R K₁ := by
  refine ⟨contMDiff_boostFactor h R l, one_le_boostFactor S hl, fun p hp => boostFactor_eq_one_of_depth_le S (by linarith), fun a x hx => ?_⟩
  have h1 : R - 3 ≤ S.depth ((𝒜.chart a).symm x) := hx.2
  have hlx : 𝒜.localize (boostFactor S R l) a x = l := boostFactor_eq_of_le_depth S (by linarith)
  rw [hlx]
  have hq0 : 0 ≤ 1 + ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ^ 2 + ‖(S.metric.frame a).connectionFormJKPart x‖ ^ 2 +
      ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ := by positivity
  calc K₁ * _ ≤ |K₁| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) hq0
    _ ≤ |K₁| * Lb := mul_le_mul_of_nonneg_left (hQ a x hx) (abs_nonneg _)
    _ ≤ l := hKl
    _ ≤ l ^ 2 := by nlinarith

theorem norm_gradient_add_norm_connectionForm_le {S : ConformalStructureData B} {R l θ₀ Lb : ℝ} (hθ₀ : 0 < θ₀) (hl : 1 ≤ l) (hKl : 4 / θ₀ ^ 2 * Lb ≤ l)
    (hQ : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | R - 3 ≤ S.depth p} a, 1 + ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ^ 2 +
      ‖(S.metric.frame a).connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ ≤ Lb) :
    ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | R - 3 ≤ S.depth p} a,
      ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ + ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ θ₀ * l := by
  intro a x hx
  have hq := hQ a x hx
  set u := ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖
  set w := ‖(S.metric.frame a).connectionFormJKPart x‖
  have hph : 0 ≤ ‖quarterTwistSelfDualCurvature (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have hLb : u ^ 2 + w ^ 2 ≤ Lb := by linarith
  have hθ2 : 0 < θ₀ ^ 2 := by positivity
  have h4 : 4 * (u ^ 2 + w ^ 2) ≤ θ₀ ^ 2 * l := by
    have : 4 / θ₀ ^ 2 * (u ^ 2 + w ^ 2) ≤ l := le_trans (mul_le_mul_of_nonneg_left hLb (by positivity)) hKl
    rw [div_mul_eq_mul_div, div_le_iff₀ hθ2] at this; linarith
  have hll : l ≤ l ^ 2 := by nlinarith
  have hsq : (u + w) ^ 2 ≤ (θ₀ * l) ^ 2 := by
    nlinarith [sq_nonneg (u - w), mul_le_mul_of_nonneg_left hll hθ2.le]
  have hθl : 0 ≤ θ₀ * l := by positivity
  nlinarith [sq_nonneg (u + w - θ₀ * l)]

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {C R θ : ℝ} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ}
  {ζ : X → ℝ} {W ε v : ℝ}

theorem pairingHypotheses_boostFactor [Fact TubeChartRadiusProperties] (h : IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v) {θ₀ l R' : ℝ} (hθ : 0 < θ) (hθθ : θ ≤ θ₀)
    (hl : 1 ≤ l) (hR : 4 ≤ R) (hR' : 4 ≤ R') (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (hpt : IsEquivariantPointwisePerturbation B fun _ => Xp)
    (hXp : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone R') a, ∀ v, ‖fderiv ℝ (Xp a x) v‖ ≤ θ₀)
    (hfar : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | R - 3 ≤ S.depth p} a,
      ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ + ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ θ₀ * l) :
    S.PairingHypotheses Ω (T.farZone R') (boostFactor S R l) Xp θ₀ := by
  have hd := h.quantitativeControl.qualitative.hasDiagonalTransitions
  refine ⟨h.quantitativeControl.qualitative, ⟨isOpen_lt continuous_const (continuous_radius hd), fun p hp => mem_of_one_lt_radius h p ?_⟩,
    ⟨contMDiff_boostFactor h.quantitativeControl.qualitative R l, fun p hp => mem_of_one_add_mul_smoothStepUp_ne_one h.quantitativeControl.qualitative hR hp⟩, hpt,
    fun p hp => ⟨cutoff_eq_one_of_four_le_radius h p ?_, one_le_boostFactor S hl p⟩, fun a x hx => ⟨?_, hXp a x hx⟩⟩
  · have : R' < T.radius p := hp
    linarith
  · have : R' < T.radius p := hp
    linarith
  · set p := (𝒜.chart a).symm x with hpdef
    have hsp : R' < T.radius p := hx.2
    have hlam1 : 1 ≤ 𝒜.localize (boostFactor S R l) a x := one_le_boostFactor S hl p
    by_cases hτ : R - 3 ≤ S.depth p
    · exact hfar a x ⟨hx.1, hτ⟩ |>.trans (le_of_eq (by rw [show 𝒜.localize (boostFactor S R l) a x = l from boostFactor_eq_of_le_depth S (by linarith)]))
    · push Not at hτ
      have hth : quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x = 0 := quarterComplexGradient_eq_zero_of_eventuallyConst (h.conformalFactor_eventuallyEq_const p (by linarith)) a hx.1 rfl
      have hz : ζ p = 1 := tubeCutoff_eq_one_of_four_le_radius h p (by linarith)
      have hkv := h.quantitativeControl.approx_logPotential_on_support a x ⟨hx.1, subset_tsupport _ (Function.mem_support.mpr (by rw [← hpdef, hz]; norm_num)),
        show S.depth p ≤ R by linarith⟩
      have hk : ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ ε := hkv.1
      have hεθ : ε ≤ θ := by
        have := h.eps_nonneg_and_le_area.2; have := h.width_pos_le_one_and_area_le.2.2; have := h.width_pos_le_one_and_area_le.2.1
        nlinarith
      rw [hth, norm_zero, zero_add]
      calc ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ θ₀ := hk.trans (hεθ.trans hθθ)
        _ = θ₀ * 1 := (mul_one _).symm
        _ ≤ θ₀ * 𝒜.localize (boostFactor S R l) a x := mul_le_mul_of_nonneg_left hlam1 (by linarith)

end
end CutoffEnergyEstimate
end MonopoleEquations
