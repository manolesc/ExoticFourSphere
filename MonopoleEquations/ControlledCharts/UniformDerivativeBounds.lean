import MonopoleEquations.ControlledCharts.ControlledChartPullbackMetric
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace ControlledHolomorphicCharts
open BubbleGluing

section
variable {ι A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem hasUniformDerivBounds_of_iteratedFDeriv_le (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (g : ι → RealFourSpace → A) (K : ℝ) (hK : 0 ≤ K)
    (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (g i) x)
    (hb : ∀ i, ∀ x ∈ S i, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (g i) x‖ ≤ K * w i) : HasUniformDerivBounds k S w g :=
  ⟨hs, K, hK, hb⟩

theorem hasUniformDerivBounds_const [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set RealFourSpace) (c : ι → A) (K : ℝ) (hK : ∀ i, ‖c i‖ ≤ K) :
    HasUniformDerivBounds k S (fun _ => 1) (fun i _ => c i) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := RealFourSpace) (A := A) (B := ℝ) (D := ℝ) k S (fun _ => 1) (fun _ => 1)).1 c
    ⟨K, fun i => by simpa using hK i⟩ (fun _ => zero_le_one)

theorem hasUniformDerivBounds_mono [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k k' : ℕ) (S : ι → Set RealFourSpace) (w w' : ι → ℝ) (g : ι → RealFourSpace → A)
    (h : HasUniformDerivBounds k S w g) (hk : k' ≤ k) (K : ℝ) (hK : 0 ≤ K) (hw : ∀ i, w i ≤ K * w' i) : HasUniformDerivBounds k' S w' g := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := RealFourSpace) (A := A) (B := ℝ) (D := ℝ) k S w w').2.2.1 g k' S h hk
    (fun _ => le_rfl) ⟨K, hK, fun i _ => hw i⟩

theorem hasUniformDerivBounds_congr [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (g g' : ι → RealFourSpace → A)
    (h : HasUniformDerivBounds k S w g) (he : ∀ i x, g' i x = g i x) : HasUniformDerivBounds k S w g' := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := RealFourSpace) (A := A) (B := ℝ) (D := ℝ) k S w w).2.2.2.1 g g' h
    (fun i x _ => Filter.Eventually.of_forall (fun y => he i y))

theorem hasUniformDerivBounds_add [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (g g' : ι → RealFourSpace → A)
    (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact ((H (ι := ι) (E := RealFourSpace) (A := A) (B := ℝ) (D := ℝ) k S w w).2.2.2.2.2.2.2.1 g g' h h').1

theorem hasUniformDerivBounds_sub [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set RealFourSpace) (w : ι → ℝ) (g g' : ι → RealFourSpace → A)
    (h : HasUniformDerivBounds k S w g) (h' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x - g' i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact ((H (ι := ι) (E := RealFourSpace) (A := A) (B := ℝ) (D := ℝ) k S w w).2.2.2.2.2.2.2.1 g g' h h').2

end

theorem isSmoothNear_sub_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A} {x : RealFourSpace}
    (h : IsSmoothNear f x) (a : A) : IsSmoothNear (fun y => f y - a) x :=
  h.mono fun _ hy => hy.sub contDiffAt_const

theorem isSmoothNear_sub {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : RealFourSpace → A} {x : RealFourSpace}
    (h : IsSmoothNear f x) (h' : IsSmoothNear g x) : IsSmoothNear (fun y => f y - g y) x :=
  (h.and h').mono fun _ hy => hy.1.sub hy.2

theorem pullback_near_potential_of_isControlledHolomorphicChart {c : ConstantChoice} {L : ℝ} {u : ComplexTwoSpace} {Φ : ComplexTwoSpace → ComplexTwoSpace} {C ε : ℝ} (h : IsControlledHolomorphicChart c L u Φ C ε) :
    ∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (pullbackGluedStructureMap c L Φ) x ∧ IsSmoothNear (pullbackGluedMetricOperator c L Φ) x ∧ IsSmoothNear (c.gluedLogVolume L ∘ realMapOfComplexPairMap Φ) x ∧
      ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun y => pullbackGluedStructureMap c L Φ y - 1) x‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ j (fun y => pullbackGluedMetricOperator c L Φ y - complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y) x‖ ≤ ε ∧
      ‖iteratedFDeriv ℝ j (fun y => c.gluedLogVolume L (realMapOfComplexPairMap Φ y) - potentialLogVolume (volumeFormPullback (c.potential (scaleParameter c L)) Φ ∘ realFourSpaceToComplexPair) y) x‖ ≤ ε :=
  fun x hx => h.data_close_to_pullbackPotential x hx

theorem one_sub_mul_norm_le_norm_apply_of_norm_sub_one_le {T : RealFourSpace →L[ℝ] RealFourSpace} {ε : ℝ} (h : ‖T - 1‖ ≤ ε) (v : RealFourSpace) : (1 - ε) * ‖v‖ ≤ ‖T v‖ := by
  have h1 : ‖(T - 1) v‖ ≤ ε * ‖v‖ :=
    ((T - 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h2 : T v = v + (T - 1) v := by simp
  rw [h2]
  have := norm_sub_norm_le v (-(T - 1) v)
  have h3 : ‖v‖ - ‖(T - 1) v‖ ≤ ‖v + (T - 1) v‖ := by
    have := norm_sub_le_norm_add v ((T - 1) v)
    linarith [norm_sub_norm_le v (-((T - 1) v)), norm_neg ((T - 1) v)]
  nlinarith

theorem sub_mul_norm_sq_le_inner_of_norm_sub_le {T S : RealFourSpace →L[ℝ] RealFourSpace} {ε a : ℝ} (h : ‖T - S‖ ≤ ε) (v : RealFourSpace)
    (hS : a * ‖v‖ ^ 2 ≤ ⟪S v, v⟫) : (a - ε) * ‖v‖ ^ 2 ≤ ⟪T v, v⟫ := by
  have h1 : |⟪(T - S) v, v⟫| ≤ ε * ‖v‖ ^ 2 := by
    calc |⟪(T - S) v, v⟫| ≤ ‖(T - S) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖T - S‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right ((T - S).le_opNorm v) (norm_nonneg _)
      _ ≤ (ε * ‖v‖) * ‖v‖ := by gcongr
      _ = ε * ‖v‖ ^ 2 := by ring
  have h2 : ⟪T v, v⟫ = ⟪S v, v⟫ + ⟪(T - S) v, v⟫ := by
    simp [inner_sub_left]
  rw [h2]
  have := (abs_le.1 h1).1
  nlinarith

end ControlledHolomorphicCharts
end MonopoleEquations
