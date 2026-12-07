import MonopoleEquations.ThickenedFiniteIndexSystems.ThickenedZeroSetRegionLifts
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LiftedChartBall

theorem exists_bounded_reparam_covering_of_isLiftedChart [Fact OrbitMapOpenSeparated] {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
    (𝒦 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒦.IsAdmissible) {n : ℕ} {V : Set (ℝ × RealCoordinateSpace n)} {ψ : ℝ × RealCoordinateSpace n → X}
    (hc : 𝒦.IsLiftedChart V ψ) (t₀ : ℝ) (h0 : (t₀, 0) ∈ V) (γ : ℝ × RealCoordinateSpace n → G) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : ℝ × RealCoordinateSpace n → E) (hΦ : ContDiffOn ℝ ∞ Φ V) :
    ∃ (D : Set (RealCoordinateSpace (1 + n))) (e : RealCoordinateSpace (1 + n) → ℝ × RealCoordinateSpace n), (∀ ζ ∈ D, e ζ ∈ V) ∧ Bornology.IsBounded D ∧
      (∃ C, LipschitzOnWith C (fun ζ => ((e ζ).1, Φ (e ζ))) D) ∧
      ∃ W ∈ 𝓝 (t₀, ψ (t₀, 0)), ∀ w ∈ 𝒦.zeroSet, w ∈ W → ∃ ζ ∈ D, (e ζ).1 = w.1 ∧
        ∃ g, 𝒦.action w.1 g w.2 = 𝒦.action (e ζ).1 (γ (e ζ)) (ψ (e ζ)) := by
  obtain ⟨hopen, hcont, hiff, -⟩ := (Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒦 hv
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hc.isOpen _ h0
  have hρ : (0 : ℝ) < ε / 2 := by linarith
  have hcb : Metric.closedBall ((t₀, 0) : ℝ × RealCoordinateSpace n) (ε / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hbb : Metric.ball ((t₀, 0) : ℝ × RealCoordinateSpace n) (ε / 2) ⊆ V :=
    Metric.ball_subset_closedBall.trans hcb
  have hdim : Module.finrank ℝ (RealCoordinateSpace (1 + n)) = Module.finrank ℝ (ℝ × RealCoordinateSpace n) := by
    simp [Module.finrank_prod]
  let e : RealCoordinateSpace (1 + n) ≃L[ℝ] ℝ × RealCoordinateSpace n := ContinuousLinearEquiv.ofFinrankEq hdim
  obtain ⟨O', hO', himg⟩ := hc.exists_isOpen_image_eq_inter _ hbb Metric.isOpen_ball
  refine ⟨e ⁻¹' Metric.closedBall (t₀, 0) (ε / 2), e, fun ζ hζ => hcb hζ, ?_, ?_, ?_⟩
  · rw [← e.image_symm_eq_preimage]
    exact ((isCompact_closedBall _ _).image e.symm.continuous).isBounded
  · have hg : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace n => (v.1, Φ v)) V := contDiffOn_fst.prodMk hΦ
    obtain ⟨K, hK⟩ := (hg.mono hcb).exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
      (isCompact_closedBall _ _)
    exact ⟨_, hK.comp e.lipschitz.lipschitzOnWith fun ζ hζ => hζ⟩
  · refine ⟨𝒦.toOrbitSpace ⁻¹' O', (hO'.preimage hcont).mem_nhds ?_, fun w hw hwW => ?_⟩
    · have : 𝒦.toOrbitSpace (t₀, ψ (t₀, 0)) ∈ (fun v => 𝒦.toOrbitSpace (v.1, ψ v)) '' Metric.ball (t₀, 0) (ε / 2) :=
        ⟨(t₀, 0), Metric.mem_ball_self hρ, rfl⟩
      rw [himg] at this
      exact this.1
    · have : 𝒦.toOrbitSpace w ∈ (fun v => 𝒦.toOrbitSpace (v.1, ψ v)) '' Metric.ball (t₀, 0) (ε / 2) := by
        rw [himg]; exact ⟨hwW, w, hw, rfl⟩
      obtain ⟨v, hv', hvw⟩ := this
      obtain ⟨h1, h, hh⟩ := (hiff w (v.1, ψ v)).1 hvw.symm
      refine ⟨e.symm v, ?_, ?_, γ v * h, ?_⟩
      · rw [mem_preimage, e.apply_symm_apply]; exact Metric.ball_subset_closedBall hv'
      · rw [e.apply_symm_apply]; exact h1
      · rw [e.apply_symm_apply, hv.act_mul, ← hh, h1]

end LiftedChartBall
end MonopoleEquations
