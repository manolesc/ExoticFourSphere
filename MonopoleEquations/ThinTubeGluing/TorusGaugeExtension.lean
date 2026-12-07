import MonopoleEquations.ThinTubeGluing.CutoffGaugeTransformation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CutoffGaugeExtension
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem gaugeAction_congr_of_eventuallyEq (m : PlanarFieldEquations.WarpedMetric) {g g' : ℂ → GaugeAmbientAlgebra 2 2} (c : ℂ → FieldSpace) {z : ℂ} (h : g =ᶠ[𝓝 z] g') :
    planarGaugeAction m g c z = planarGaugeAction m g' c z := by
  have hpz : Continuous planeComplexCoord := by
    have e : planeComplexCoord = fun x => Complex.equivRealProdCLM.symm
        ((EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ) x, (EuclideanSpace.proj (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ) x) := by
      funext x; rfl
    rw [e]; fun_prop
  have h' : (fun x => g (planeComplexCoord x)) =ᶠ[𝓝 (complexEmbedding z)] (fun x => g' (planeComplexCoord x)) := by
    have := hpz.tendsto (complexEmbedding z)
    rw [complexCoord_complexEmbedding] at this
    exact this.eventually h
  unfold planarGaugeAction gaugeTransform Frame.directionalDeriv
  rw [h'.fderiv_eq]
  simp only [h'.eq_of_nhds, h.eq_of_nhds]

theorem toBranchedFrame_congr (y : Fin 4 → ℝ) {c c' : ℂ → FieldSpace} {u : ℂ} (h : c (threeHalvesPow u) = c' (threeHalvesPow u)) :
    toBranchedFrame y c u = toBranchedFrame y c' u := by
  simp only [toBranchedFrame, toBranchedFrameVariation, h]

theorem toBranchedFrame_snd (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (u : ℂ) :
    (toBranchedFrame y c u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y u) (c (threeHalvesPow u)).snd := by
  simp [toBranchedFrame, toBranchedFrameVariation, fieldSymmetryAction_snd]

theorem toBranchedFrame_sub (y : Fin 4 → ℝ) (c c' : ℂ → FieldSpace) (u : ℂ) :
    toBranchedFrame y c u - toBranchedFrame y c' u = fieldSymmetryAction (branchedFrameChange y u) (c (threeHalvesPow u) - c' (threeHalvesPow u)) := by
  simp only [toBranchedFrame, toBranchedFrameVariation, map_sub]; abel

end CutoffGaugeExtension

namespace CutoffGaugeExtension
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem gaugeAction_cutoffGaugeTransformation_eq_self_of_norm_lt [Fact GaugeActionCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact NormalizedOneAddIsGaugeChart] {Z : MatterSpace → GaugeAlgebra} {ρ : ℝ} {c : ℂ → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c puncturedPlane) {z : ℂ} (hz : z ≠ 0) (hzρ : ‖z‖ < ρ) :
    planarGaugeAction (warpedMetric 0) (cutoffGaugeTransformation Z ρ c) c z = c z := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsm : (warpedMetric 0).IsSmoothPositiveOn puncturedPlane := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 h0).1
  have hk : cutoffGaugeTransformation Z ρ c =ᶠ[𝓝 z] (1 : ℂ → GaugeAmbientAlgebra 2 2) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzρ] with w hw
    rw [Pi.one_apply]; exact cutoffGaugeTransformation_eq_one_of_norm_le ρ c (le_of_lt hw)
  rw [gaugeAction_congr_of_eventuallyEq (warpedMetric 0) c hk]
  exact ((Fact.out : GaugeActionCoordFormulas) (warpedMetric 0) puncturedPlane hsm 1 ⟨contDiffOn_const, fun _ _ => one_mem _⟩ c hc).2.2.1 z hz

def extendByTorusGauge (y : Fin 4 → ℝ) (cU c : ℂ → FieldSpace) (u : ℂ) : FieldSpace := if ‖u‖ < 1 / 2 then cU u else toBranchedFrame y c u

theorem isExt_of_eq_on_punctured_unit_disk {y : Fin 4 → ℝ} {cU c : ℂ → FieldSpace} (hcU : ContDiff ℝ ∞ cU) (hc : ContDiffOn ℝ ∞ (toBranchedFrame y c) puncturedPlane)
    (h : ∀ u, u ≠ 0 → ‖u‖ < 1 → toBranchedFrame y c u = cU u) : IsBranchedExtension y c (extendByTorusGauge y cU c) := by
  have hfar : ∀ u, u ≠ 0 → extendByTorusGauge y cU c u = toBranchedFrame y c u := by
    intro u hu
    unfold extendByTorusGauge
    split_ifs with h1
    · exact (h u hu (by linarith)).symm
    · rfl
  have hnear : ∀ u, ‖u‖ < 1 → extendByTorusGauge y cU c u = cU u := by
    intro u hu
    unfold extendByTorusGauge
    split_ifs with h1
    · rfl
    · have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; norm_num at h1
      exact h u hu0 hu
  refine ⟨contDiff_iff_contDiffAt.2 fun u => ?_, hfar⟩
  by_cases hu : ‖u‖ < 1
  · refine hcU.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with w hw
    exact hnear w hw
  · have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; norm_num at hu
    refine (hc.contDiffAt (isOpen_puncturedPlane.mem_nhds hu0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_puncturedPlane.mem_nhds hu0] with w hw
    exact hfar w hw

theorem uPlaneSolution_gaugeTransform [Fact GaugeActionCoordFormulas] [Fact BranchedCoverMetricProperties] {t₀ t' R : ℝ} {e : ℂ → BoundedPolynomialMap} {h : GaugeAmbientAlgebra 2 2} {cU zU : ℂ → FieldSpace}
    (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryGauge Set.univ g) (hU : IsEquivariantFiniteDefectSolution t₀ t' R e h cU) (he : ∀ u, (e u).IsEquivariant)
    (hz : zU = planarGaugeAction branchedCoverMetric g cU) (hsm : ContDiff ℝ ∞ zU) (heq : IsThreefoldEquivariant h zU) : IsEquivariantFiniteDefectSolution t₀ t' R e h zU := by
  have hmU : branchedCoverMetric.IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCoverMetricProperties).1
  have hGF := (Fact.out : GaugeActionCoordFormulas) branchedCoverMetric Set.univ hmU g hg cU hU.contDiff.contDiffOn
  refine ⟨hU.unitary_mem, hsm, heq, fun u => ?_, fun u hu => ?_, ?_⟩
  · rw [hz, (hGF.2.2.2 u trivial).2.2.2.2.2.2.2.2.2.2.2.1 e _ (he u), hU.eqn_eq_zero u, map_zero]
  · rw [hz]
    show ‖bifundamentalDoubletFirstRep.groupAction (g u) (cU u).snd‖ ≤ 2
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hg.mem_unitary u trivial)]
    exact hU.norm_snd_le_two u hu
  · refine hU.integrable_defect.congr (ae_of_all _ fun u => ?_)
    simp only [hz, (hGF.2.2.2 u trivial).2.2.2.2.2.2.2.2.2.1 t₀ t']

end CutoffGaugeExtension
end MonopoleEquations
