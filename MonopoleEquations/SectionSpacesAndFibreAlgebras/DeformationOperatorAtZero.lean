import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FiniteRankLimitConjugation
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace InvariantOrientationSymmetryValuedGauge

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem differentiableAt_fieldEquation_symmetryValuedGauge (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) : DifferentiableAt ℝ (𝒢.fieldEquation t) x := by
  have := ((h.contDiff_fieldEquation.differentiable (by simp)) (t, x)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)
  exact this

theorem deformationOperator_action_zero_symmetryValuedGauge (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (γ : G) :
    𝒢.deformationOperator t (𝒢.action t γ 0) = conjugate (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) (𝒢.deformationOperator t 0) := by
  set c := 𝒢.action t γ 0 with hc
  have haff : ∀ x, 𝒢.action t γ x = c + (𝒢.configurationAction γ : X →L[ℝ] X) x := fun x => by
    have := h.action_sub t γ x 0
    simp only [sub_zero] at this
    rw [← hc] at this
    rw [ContinuousLinearEquiv.coe_coe, ← this]; abel
  have hDF : 𝒢.linearizedEquation t c ∘L (𝒢.configurationAction γ : X →L[ℝ] X) = (𝒢.equationAction γ : Y →L[ℝ] Y) ∘L 𝒢.linearizedEquation t 0 := by
    have ha : HasFDerivAt (fun x => c + (𝒢.configurationAction γ : X →L[ℝ] X) x) (𝒢.configurationAction γ : X →L[ℝ] X) 0 :=
      ((𝒢.configurationAction γ : X →L[ℝ] X).hasFDerivAt).const_add c
    have hF : HasFDerivAt (𝒢.fieldEquation t) (𝒢.linearizedEquation t c) (c + (𝒢.configurationAction γ : X →L[ℝ] X) 0) := by
      rw [map_zero, add_zero]; exact (differentiableAt_fieldEquation_symmetryValuedGauge 𝒢 h t c).hasFDerivAt
    have h1 := hF.comp (0 : X) ha
    have h2 : HasFDerivAt (fun x => 𝒢.fieldEquation t (c + (𝒢.configurationAction γ : X →L[ℝ] X) x))
        ((𝒢.equationAction γ : Y →L[ℝ] Y) ∘L 𝒢.linearizedEquation t 0) 0 := by
      have e : (fun x => 𝒢.fieldEquation t (c + (𝒢.configurationAction γ : X →L[ℝ] X) x)) =
          fun x => (𝒢.equationAction γ : Y →L[ℝ] Y) (𝒢.fieldEquation t x) := by
        funext x; rw [← haff, h.fieldEquation_action]; rfl
      rw [e]; exact (𝒢.equationAction γ : Y →L[ℝ] Y).hasFDerivAt.comp (0 : X) (differentiableAt_fieldEquation_symmetryValuedGauge 𝒢 h t 0).hasFDerivAt
    exact h1.unique h2
  have hDF' : ∀ v, 𝒢.linearizedEquation t c v = 𝒢.equationAction γ (𝒢.linearizedEquation t 0 ((𝒢.configurationAction γ).symm v)) := fun v => by
    have := congrArg (fun A : X →L[ℝ] Y => A ((𝒢.configurationAction γ).symm v)) hDF
    simpa using this
  have hδ : ∀ v, 𝒢.gaugeFixing t c v = 𝒢.gaugeFixingAction γ (𝒢.gaugeFixing t 0 ((𝒢.configurationAction γ).symm v)) := fun v => by
    have := h.gaugeFixing_equivariant t 0 γ ((𝒢.configurationAction γ).symm v)
    simpa [← hc] using this
  ext v
  · simp [ParametrizedGaugeSystem.deformationOperator, conjugate, hDF']
  · simp [ParametrizedGaugeSystem.deformationOperator, conjugate, hδ]

theorem continuous_deformationOperator_zero_symmetryValuedGauge (h : 𝒢.SatisfiesGlobalAxioms) : Continuous fun t => 𝒢.deformationOperator t 0 := by
  have hF := h.contDiff_fieldEquation
  have hc := hF.continuous_fderiv (by simp)
  have hDF : ∀ t, 𝒢.linearizedEquation t 0 =
      (fderiv ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ X) := by
    intro t
    have h2 := ((hF.differentiable (by simp)) (t, 0)).hasFDerivAt.comp (0 : X)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (0 : X))
    exact h2.fderiv
  have h1 : Continuous fun t => 𝒢.linearizedEquation t 0 := by
    simp_rw [hDF]
    exact (hc.comp (continuous_id.prodMk continuous_const)).clm_comp continuous_const
  have h2 : Continuous fun t => 𝒢.gaugeFixing t 0 :=
    h.contDiff_gaugeFixing.continuous.comp (continuous_id.prodMk continuous_const)
  have := (ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ (E := X) (F := Y) (G := L')).continuous.comp
    (h1.prodMk h2)
  exact this

theorem continuous_deformationOperator_zero_prod_zero_symmetryValued (h : 𝒢.SatisfiesGlobalAxioms) (r : ℕ) : Continuous fun t => (𝒢.deformationOperator t 0).prod (0 : X →L[ℝ] RealCoordinateSpace r) := by
  have := (ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ (E := X) (F := Y × L') (G := RealCoordinateSpace r)).continuous.comp
    ((continuous_deformationOperator_zero_symmetryValuedGauge 𝒢 h).prodMk (continuous_const (y := (0 : X →L[ℝ] RealCoordinateSpace r))))
  exact this

end InvariantOrientationSymmetryValuedGauge
end MonopoleEquations
