import MonopoleEquations.BubbleTreeModels.DensityAtomDecomposition
open scoped ContDiff Topology RealInnerProductSpace NNReal Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A Θ : Type} [PseudoMetricSpace A] {U : Set A} {G : A → Θ → Prop}

theorem boundedWithLinearDistBoundWhere_of_linearDistBoundOn {W : Type} [NormedAddCommGroup W] {D : Set A} {f : A → W} {K : ℝ≥0}
    (hf : LipschitzOnWith K f D) {x₀ : A} (hx₀ : x₀ ∈ D) (hU : U ⊆ D ∩ ball x₀ 1) :
    BoundedWithLinearDistBoundWhere U G (fun x _ => f x) := by
  refine boundedWithLinearDistBoundWhere_of_linearDistBound_on (‖f x₀‖ + K) K (fun x hx => ?_) (hf.mono fun x hx => (hU hx).1)
  have h1 := hf.dist_le_mul x (hU hx).1 x₀ hx₀
  have h2 : dist x x₀ ≤ 1 := (mem_ball.1 (hU hx).2).le
  rw [dist_eq_norm] at h1
  have h3 : ‖f x‖ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := norm_le_norm_sub_add _ _
  have h4 : (K : ℝ) * dist x x₀ ≤ K := mul_le_of_le_one_right K.2 h2
  linarith

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

open Classical in
theorem exists_nhds_chartExtendByZero_eq_zero_or_eq_transition (h𝒜 : 𝒜.IsAdmissible) {a b : Fin 𝒜.numCharts} {f : RealFourSpace → ℝ} (hfc : IsCompact (tsupport f))
    (hfU : tsupport f ⊆ 𝒜.chartTarget a) {D : Set A} {q : A → X} {Ev : A → RealFourSpace}
    (hq : ∀ x ∈ D, q x ∈ (𝒜.chart b).source ∧ 𝒜.chart b (q x) = Ev x) (hE : ContinuousOn Ev D) {x₀ : A}
    (hx₀ : x₀ ∈ D) : ∃ W ∈ 𝓝[D] x₀, ∃ S : Set RealFourSpace, IsCompact S ∧ S ⊆ 𝒜.overlap b a ∧
      ((∀ x ∈ W, (if q x ∈ (𝒜.chart a).source then f (𝒜.chart a (q x)) else 0) = 0) ∨
       (∀ x ∈ W, Ev x ∈ S ∧ (if q x ∈ (𝒜.chart a).source then f (𝒜.chart a (q x)) else 0) = f (𝒜.transition b a (Ev x)))) := by
  set Kc : Set X := (𝒜.chart a).symm '' tsupport f
  have hKc : IsCompact Kc := hfc.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hfU)
  have hqE : ∀ x ∈ D, q x = (𝒜.chart b).symm (Ev x) := fun x hx => by
    rw [← (hq x hx).2, (𝒜.chart b).left_inv (hq x hx).1]
  have hEt : ∀ x ∈ D, Ev x ∈ (𝒜.chart b).target := fun x hx => (hq x hx).2 ▸ (𝒜.chart b).map_source (hq x hx).1
  have hqc : ContinuousWithinAt q D x₀ := by
    have : ContinuousWithinAt (fun x => (𝒜.chart b).symm (Ev x)) D x₀ :=
      ((𝒜.chart b).continuousOn_symm.continuousAt ((𝒜.chart b).open_target.mem_nhds (hEt x₀ hx₀))).comp_continuousWithinAt
        (hE x₀ hx₀)
    exact this.congr (fun x hx => hqE x hx) (hqE x₀ hx₀)
  by_cases h1 : q x₀ ∈ Kc
  · obtain ⟨w, hw, hwq⟩ := h1
    have hs : q x₀ ∈ (𝒜.chart a).source := hwq ▸ (𝒜.chart a).map_target (hfU hw)
    have hov : Ev x₀ ∈ 𝒜.overlap b a := ⟨hEt x₀ hx₀, by
      show (𝒜.chart b).symm (Ev x₀) ∈ (𝒜.chart a).source
      rw [← hqE x₀ hx₀]; exact hs⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (h𝒜.isOpen_overlap b a) _ hov
    refine ⟨Ev ⁻¹' ball (Ev x₀) (δ / 2) ∩ D, inter_mem (hE x₀ hx₀ (ball_mem_nhds _ (by linarith)))
      self_mem_nhdsWithin, closedBall (Ev x₀) (δ / 2), isCompact_closedBall _ _,
      (closedBall_subset_ball (by linarith)).trans hball, Or.inr fun x hx => ?_⟩
    have hx1 : Ev x ∈ 𝒜.overlap b a := hball (ball_subset_ball (by linarith) hx.1)
    refine ⟨ball_subset_closedBall hx.1, ?_⟩
    have hqs : q x ∈ (𝒜.chart a).source := by rw [hqE x hx.2]; exact hx1.2
    rw [if_pos hqs, hqE x hx.2]; rfl
  · have hc : IsClosed Kc := hKc.isClosed
    refine ⟨q ⁻¹' Kcᶜ, hqc (hc.isOpen_compl.mem_nhds h1), ∅, isCompact_empty, empty_subset _,
      Or.inl fun x hx => ?_⟩
    split_ifs with hs
    · by_contra h
      exact hx ⟨_, subset_tsupport _ h, (𝒜.chart a).left_inv hs⟩
    · rfl

end MonopoleEquations.WeightDistControl
