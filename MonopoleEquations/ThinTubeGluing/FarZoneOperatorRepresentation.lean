import MonopoleEquations.ThinTubeGluing.SeedNeighborhoodCoefficientBounds
import MonopoleEquations.ThinTubeGluing.SeedSliceInfinitesimalGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LinearizedGaugeCoefficients
variable (y : Fin 4 → ℝ) (Xi : RealFourSpace × MatterSpace → MatterSpace →L[ℝ] GaugeAlgebra)

theorem contDiffOn_coefficients_farAnnulus [Fact CoverCoordinateDeckProperties] {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hsd : ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0})
    (hXi : ContDiffOn ℝ ∞ Xi ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁)) {R : ℝ} (hR : 0 < R + 2)
    {c : RealFourSpace → FieldSpace} {e : Frame} (hc : ContDiffOn ℝ ∞ c (farAnnulus R)) (he : ContDiffOn ℝ ∞ e (farAnnulus R))
    (hw : ∀ x ∈ farAnnulus R, ‖(c x).snd - rotatingSeedOfType y x‖ ≤ δ₁ / 2) :
    ContDiffOn ℝ ∞ (infinitesimalGaugeAlongField y Xi c) (farAnnulus R) ∧ ContDiffOn ℝ ∞ (firstOrderCoefficient y Xi c e) (farAnnulus R) ∧
      ContDiffOn ℝ ∞ (zerothOrderCoefficient y Xi c e) (farAnnulus R) := by
  have key : ∀ x₀ ∈ farAnnulus R, ∃ V : Set RealFourSpace, IsOpen V ∧ x₀ ∈ V ∧ ContDiffOn ℝ ∞ (infinitesimalGaugeAlongField y Xi c) V ∧
      ContDiffOn ℝ ∞ (firstOrderCoefficient y Xi c e) V ∧ ContDiffOn ℝ ∞ (zerothOrderCoefficient y Xi c e) V := by
    intro x₀ hx₀
    obtain ⟨⟨C1, h1⟩, ⟨C2, h2⟩, ⟨C3, h3⟩⟩ := uniformContDiffBound_coefficients y Xi hδ₁ hsd hXi
      (a := max |x₀ 1| |x₀ 3| + 1) (M := jetNormSum c e x₀ + 1) hR (⊤ : Filter Unit) (fun _ => c) (fun _ => e)
      (fun _ => hc) (fun _ => he) (fun _ => hw)
    have g1' := eventually_top.1 h1 ()
    have g2 := eventually_top.1 h2 ()
    have g3 := eventually_top.1 h3 ()
    refine ⟨_, g1'.1, ⟨⟨hx₀, ?_, ?_⟩, ?_⟩, g1'.2.1, g2.2.1, g3.2.1⟩
    · linarith [le_max_left |x₀ 1| |x₀ 3|]
    · linarith [le_max_right |x₀ 1| |x₀ 3|]
    · show jetNormSum c e x₀ < jetNormSum c e x₀ + 1
      linarith
  refine ⟨fun x₀ hx₀ => ?_, fun x₀ hx₀ => ?_, fun x₀ hx₀ => ?_⟩ <;>
    obtain ⟨V, hVo, hxV, s1, s2, s3⟩ := key x₀ hx₀
  · exact (s1.contDiffAt (hVo.mem_nhds hxV)).contDiffWithinAt
  · exact (s2.contDiffAt (hVo.mem_nhds hxV)).contDiffWithinAt
  · exact (s3.contDiffAt (hVo.mem_nhds hxV)).contDiffWithinAt

end LinearizedGaugeCoefficients

open LinearizedGaugeCoefficients in
theorem farZoneOperatorRepresentation [Fact RotatingSeedSliceProperties] [Fact ExactZeroUniformBounds] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] : FarZoneOperatorRepresentation := by
  obtain ⟨δ₁, hδ₁, K, hK, hU⟩ := (Fact.out : RotatingSeedSliceProperties)
  refine ⟨δ₁ / 3, by positivity, fun δ hδ y R z N₀ hM => ?_⟩
  obtain ⟨hsd, -, hiff, -, -, hcoer, Xi, Ze, hXi, -, hXiP⟩ := hU y hM.mem_positiveClassTypes
  obtain ⟨θ, hθ, C₀, hRB⟩ := (Fact.out : ExactZeroUniformBounds) y δ R z N₀ 1 hM one_pos
  have hR2 : 0 < R + 2 := by linarith [hM.two_le_radius]
  have hTT : ∀ ρ : ℝ, IsOpen (tube ρ) := fun ρ => ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1
  have hUT : ∀ {L ρ e N c}, IsExactZeroNearModel y δ R θ z N₀ L ρ e N c → farAnnulus R ⊆ tube ρ := fun hRef x hx =>
    show threeHalvesRadius x < _ from lt_trans hx.2 hRef.add_six_lt_radius
  have hwlt : ∀ {L ρ e N c}, IsExactZeroNearModel y δ R θ z N₀ L ρ e N c → ∀ x ∈ farAnnulus R,
      (c x).snd - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖(c x).snd - rotatingSeedOfType y x‖ < δ := fun hRef x hx =>
    (hiff δ x _).1 (hRef.isUnitaryGauge x (by linarith [hx.1]) hx.2.le)
  have hw : ∀ {L ρ e N c}, IsExactZeroNearModel y δ R θ z N₀ L ρ e N c → ∀ x ∈ farAnnulus R,
      ‖(c x).snd - rotatingSeedOfType y x‖ ≤ δ₁ / 2 := fun hRef x hx => by
    have := (hwlt hRef x hx).2
    linarith
  have hcs : ∀ {L ρ e N c}, IsExactZeroNearModel y δ R θ z N₀ L ρ e N c → ContDiffOn ℝ ∞ c (farAnnulus R) :=
    fun hRef => hRef.solvesOn.1.mono (hUT hRef)
  have hes : ∀ {L ρ e N c}, IsExactZeroNearModel y δ R θ z N₀ L ρ e N c → ContDiffOn ℝ ∞ e (farAnnulus R) :=
    fun hRef => hRef.frame_isSmoothOn.contDiffOn.mono (hUT hRef)
  let ι := {t : DeckLattice × ℝ × Frame × (RealFourSpace → MatterSpace → EquationSpace) × (RealFourSpace → FieldSpace) //
    IsExactZeroNearModel y δ R θ z N₀ t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2}
  obtain ⟨⟨CX, hCX⟩, ⟨Ca, hCa⟩, ⟨Cb, hCb⟩⟩ := uniformContDiffBound_coefficients y Xi hδ₁ hsd hXi (a := 5)
    (M := 20 * |C₀| + 1) hR2 (⊤ : Filter ι) (fun t => t.1.2.2.2.2) (fun t => t.1.2.2.1)
    (fun t => hcs t.2) (fun t => hes t.2) (fun t => hw t.2)
  refine ⟨θ, hθ, max CX (max Ca Cb), fun L ρ e N c hRef => ?_⟩
  let t : ι := ⟨(L, ρ, e, N, c), hRef⟩
  have gX := eventually_top.1 hCX t
  have ga := eventually_top.1 hCa t
  have gb := eventually_top.1 hCb t
  obtain ⟨hBe, hBc, -⟩ := hRB L ρ e N c hRef
  have hin : farAnnulus R ∩ box 4 (R + 6) ⊆ boundedJetSlab R 5 (20 * |C₀| + 1) c e := by
    intro x hx
    refine ⟨⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2.1]⟩, ?_⟩
    show jetNormSum c e x < _
    have h1 : jetNormSum c e x ≤ ∑ j ∈ Finset.range 10, (C₀ + C₀) := Finset.sum_le_sum fun j hj =>
      add_le_add (hBc x hx.2 j (by simp at hj; omega)) (hBe x hx.2 j (by simp at hj; omega))
    simp at h1
    linarith [le_abs_self C₀]
  obtain ⟨sX, sa, sb⟩ := contDiffOn_coefficients_farAnnulus y Xi hδ₁ hsd hXi hR2 (hcs hRef) (hes hRef) (hw hRef)
  refine ⟨firstOrderCoefficient y Xi c e, zerothOrderCoefficient y Xi c e, infinitesimalGaugeAlongField y Xi c, sa, sb, sX, fun x hx j hj => ?_, fun x hx j hj => ?_,
    fun x hx j hj => ?_, fun v ξ hPP hξ => ?_⟩
  · exact (ga.2.2 j hj x (hin hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (gb.2.2 j hj x (hin hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (gX.2.2 j hj x (hin hx)).trans (le_max_left _ _)
  have hxi : ∀ x ∈ farAnnulus R, ξ x = -infinitesimalGaugeAlongField y Xi c x ((v - infinitesimalGaugeAction e c ξ) x).snd := by
    intro x hx
    have hpz : planeComplexCoord x ≠ 0 := complexCoord_ne_zero_of_le hR2 hx.1.le
    have hwl : ‖(c x).snd - rotatingSeedOfType y x‖ < δ₁ := by linarith [hw hRef x hx]
    have hcv := (hiff δ x _).1 (hPP.isUnitaryGauge_add x hx.1.le hx.2.le)
    exact eq_neg_infinitesimalGaugeAlongField_of_mem_seedSlice y Xi ((hXiP x _ hpz hwl).1) (fun η => (hcoer x _ hwl η).2) (hwlt hRef x hx).1 hcv.1
  intro x hx
  refine ⟨hxi x hx, ?_⟩
  have hvs : ContDiffOn ℝ ∞ v (tube ρ) :=
    (hPP.solvesOn_add.1.sub hRef.solvesOn.1).congr fun x _ => by simp
  have hinf : ContDiffOn ℝ ∞ (infinitesimalGaugeAction e c ξ) (tube ρ) :=
    (((Fact.out : DeformationOperatorCalculus).2 e (tube ρ) N c hRef.frame_isSmoothOn hRef.isTubeBackground.contDiffOn_rhs hRef.solvesOn.1 hRef.isTubeBackground.map_groupAction).2.2.2.2.1 ξ hξ).1
  have hxT : tube ρ ∈ 𝓝 x := (hTT ρ).mem_nhds (hUT hRef hx)
  have hpd : DifferentiableAt ℝ (v - infinitesimalGaugeAction e c ξ) x :=
    ((hvs.sub hinf).contDiffAt hxT).differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ (infinitesimalGaugeAlongField y Xi c) x :=
    (sX.contDiffAt ((isOpen_farAnnulus R).mem_nhds hx)).differentiableAt (by simp)
  exact eq_firstOrderOp_of_eq_neg_infinitesimalGauge y Xi (isOpen_farAnnulus R) hx hXd hpd hxi

instance instFactFarZoneOperatorRepresentation
    [Fact RotatingSeedSliceProperties] [Fact ExactZeroUniformBounds] [Fact CoverCoordinateDeckProperties] [Fact DeformationOperatorCalculus] : Fact FarZoneOperatorRepresentation := ⟨farZoneOperatorRepresentation⟩

end MonopoleEquations
