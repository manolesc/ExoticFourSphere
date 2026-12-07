import MonopoleEquations.BubbleTreeModels.DistControlOfSmoothness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence
variable {r s : ℕ}

theorem exists_norm_le_of_mem_unitary [CompactSpace (GaugeGroup r s)] : ∃ R, 0 ≤ R ∧ ∀ u ∈ unitary (GaugeAmbientAlgebra r s), ‖u‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_range (continuous_subtype_val (p := fun u => u ∈ unitary (GaugeAmbientAlgebra r s)))).isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun u hu => (hR u ⟨⟨u, hu⟩, rfl⟩).trans (le_max_left _ _)⟩

theorem exists_groupAction_norm_le_and_sub_le_on_closedBall {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ (∀ a ∈ closedBall (0 : GaugeAmbientAlgebra r s) R, ‖P.groupAction a‖ ≤ C) ∧
      ∀ a ∈ closedBall (0 : GaugeAmbientAlgebra r s) R, ∀ a' ∈ closedBall (0 : GaugeAmbientAlgebra r s) R, ‖P.groupAction a - P.groupAction a'‖ ≤ C * ‖a - a'‖ :=
  exists_norm_le_and_norm_sub_le_of_contDiffOn_isCompact isOpen_univ (hP.contDiff_groupAction.of_le (by simp)).contDiffOn (isCompact_closedBall _ _) (subset_univ _)

theorem groupAction_star_mul_sub_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) {Ca R : ℝ}
    (hact : ∀ a ∈ closedBall (0 : GaugeAmbientAlgebra r s) R, ∀ a' ∈ closedBall (0 : GaugeAmbientAlgebra r s) R, ‖P.groupAction a - P.groupAction a'‖ ≤ Ca * ‖a - a'‖)
    (hactb : ∀ a ∈ closedBall (0 : GaugeAmbientAlgebra r s) R, ‖P.groupAction a‖ ≤ Ca) {p p' g : GaugeAmbientAlgebra r s} (hp : ‖star (p * g)‖ ≤ R)
    (hp' : ‖star (p' * g)‖ ≤ R) (v u u' : V) :
    |⟪v, P.groupAction (star (p * g)) u⟫ - ⟪v, P.groupAction (star (p' * g)) u'⟫| ≤
      ‖v‖ * (Ca * (‖p - p'‖ * ‖g‖) * ‖u‖ + Ca * ‖u - u'‖) := by
  rw [← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have e : P.groupAction (star (p * g)) u - P.groupAction (star (p' * g)) u' =
      (P.groupAction (star (p * g)) - P.groupAction (star (p' * g))) u + P.groupAction (star (p' * g)) (u - u') := by
    rw [ContinuousLinearMap.sub_apply, map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (hact _ (mem_closedBall_zero_iff.2 hp) _ (mem_closedBall_zero_iff.2 hp')).trans ?_
    have hC : 0 ≤ Ca := (norm_nonneg _).trans (hactb _ (mem_closedBall_zero_iff.2 hp))
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← star_sub, norm_star, ← sub_mul]
    exact norm_mul_le _ _
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hactb _ (mem_closedBall_zero_iff.2 hp')) (norm_nonneg _))

theorem continuous_smul_of_tsupport_subset {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → ℝ} {g : RealFourSpace → W}
    {O : Set RealFourSpace} (hO : IsOpen O) (hf : Continuous f) (hfO : tsupport f ⊆ O) (hg : ContinuousOn g O) :
    Continuous fun z => f z • g z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact hf.continuousAt.smul (hg.continuousAt (hO.mem_nhds hz))
  · have h1 : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hfO h)
    have h2 : (fun z => f z • g z) =ᶠ[𝓝 z] fun _ => 0 := h1.mono fun w hw => by simp [hw]
    exact (continuousAt_const.congr h2.symm)

theorem sectionPairing_sub_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} (P : QuaternionicRepresentation r s V)
    (Λ Λ' : ChartPotentialData r s V k) (y : RealFourSpace) (g : GaugeGroup r s) (κ κ' : RealFourSpace → RealFourSpace) (c : ℝ) (u u' : RealFourSpace → V) {φ : RealFourSpace → ℝ}
    (hφ : IsSmoothTestFunction φ) (v : V) {B : ℝ}
    (hc : Continuous fun z => Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫)
    (hc' : Continuous fun z => Λ'.outerCutoff (κ' z) * ⟪v, P.groupAction (star (Λ'.radialGauge y g (κ' z))) (u' (κ' z))⟫)
    (hpt : ∀ z ∈ tsupport φ, |Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫ -
      Λ'.outerCutoff (κ' z) * ⟪v, P.groupAction (star (Λ'.radialGauge y g (κ' z))) (u' (κ' z))⟫| ≤ B) :
    |Λ.sectionPairing P y g κ c u φ v - Λ'.sectionPairing P y g κ' c u' φ v| ≤ (∫ z, |φ z|) * |c| * B := by
  set F := fun z => Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫ with hF
  set F' := fun z => Λ'.outerCutoff (κ' z) * ⟪v, P.groupAction (star (Λ'.radialGauge y g (κ' z))) (u' (κ' z))⟫ with hF'
  have e1 : Λ.sectionPairing P y g κ c u φ v = c * ∫ z, φ z * F z := by
    rw [← integral_const_mul]; unfold ChartPotentialData.sectionPairing; congr 1; ext z; simp only [hF]; ring
  have e2 : Λ'.sectionPairing P y g κ' c u' φ v = c * ∫ z, φ z * F' z := by
    rw [← integral_const_mul]; unfold ChartPotentialData.sectionPairing; congr 1; ext z; simp only [hF']; ring
  have i1 : Integrable (fun z => φ z * F z) := (hφ.1.continuous.mul hc).integrable_of_hasCompactSupport
    (hφ.2.mul_right)
  have i2 : Integrable (fun z => φ z * F' z) := (hφ.1.continuous.mul hc').integrable_of_hasCompactSupport
    (hφ.2.mul_right)
  have i3 : Integrable (fun z => |φ z|) := hφ.1.continuous.abs.integrable_of_hasCompactSupport hφ.2.abs
  rw [e1, e2, ← mul_sub, abs_mul, ← integral_sub i1 i2, mul_comm (∫ z, |φ z|) |c|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_mul_const]
  refine integral_mono (i1.sub i2).abs (i3.mul_const _) fun z => ?_
  simp only [← mul_sub, abs_mul]
  by_cases hz : z ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_left (hpt z hz) (abs_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hz]; simp

def cotangentTensorMapCLM (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] CotangentTensor W →L[ℝ] CotangentTensor W :=
  LinearMap.toContinuousLinearMap
    { toFun := fun O => pullbackTensorMap O (ContinuousLinearMap.id ℝ W)
      map_add' := fun O O' => by
        ext w i : 2
        simp [pullbackTensorMap, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c O => by
        ext w i : 2
        simp [pullbackTensorMap, Finset.smul_sum, smul_smul] }

theorem coordinatePotential_apply (e : Frame) (A : GaugePotential r s) (w : RealFourSpace) :
    coordinatePotential e A w = cotangentTensorMapCLM (InfinitesimalGaugeAlgebra r s) ((e w).inverse) (A w) := rfl

theorem isBoundedDistControlledOn_bilinear {A E W1 W2 W3 : Type} [PseudoMetricSpace A] [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W1] [NormedSpace ℝ W1] [SeminormedAddCommGroup W2] [NormedSpace ℝ W2]
    [SeminormedAddCommGroup W3] [NormedSpace ℝ W3] (Bf : W1 →L[ℝ] W2 →L[ℝ] W3) {U : Set A} {H : Set E}
    {f : A → E → W1} {g : A → E → W2} {M1 Mg : ℝ} (hf : IsBoundedDistControlledOn U H f M1) (hg : IsBoundedDistControlledOn U H g Mg) :
    IsBoundedDistControlledOn U H (fun x p => Bf (f x p) (g x p)) (2 * ‖Bf‖ * M1 * Mg) := by
  intro x hx x' hx' p hp p' hp'
  obtain ⟨f1, f2⟩ := hf x hx x' hx' p hp p' hp'
  obtain ⟨g1, g2⟩ := hg x hx x' hx' p hp p' hp'
  have f3 := (hf x' hx' x' hx' p' hp' p' hp').1
  have hM1 : 0 ≤ M1 := (norm_nonneg _).trans f1
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans g1
  have hB := norm_nonneg Bf
  have hdd : 0 ≤ dist x x' + ‖p - p'‖ := by positivity
  constructor
  · refine (Bf.le_opNorm₂ _ _).trans ?_
    have : ‖Bf‖ * ‖f x p‖ * ‖g x p‖ ≤ ‖Bf‖ * M1 * Mg :=
      mul_le_mul (mul_le_mul_of_nonneg_left f1 hB) g1 (norm_nonneg _) (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hB hM1) hMg]
  · have e : Bf (f x p) (g x p) - Bf (f x' p') (g x' p') =
        Bf (f x p - f x' p') (g x p) + Bf (f x' p') (g x p - g x' p') := by
      rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a1 := Bf.le_opNorm₂ (f x p - f x' p') (g x p)
    have a2 := Bf.le_opNorm₂ (f x' p') (g x p - g x' p')
    have b1 : ‖Bf‖ * ‖f x p - f x' p'‖ * ‖g x p‖ ≤ ‖Bf‖ * (M1 * (dist x x' + ‖p - p'‖)) * Mg :=
      mul_le_mul (mul_le_mul_of_nonneg_left f2 hB) g1 (norm_nonneg _) (by positivity)
    have b2 : ‖Bf‖ * ‖f x' p'‖ * ‖g x p - g x' p'‖ ≤ ‖Bf‖ * M1 * (Mg * (dist x x' + ‖p - p'‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left f3 hB) g2 (norm_nonneg _) (by positivity)
    nlinarith

end MonopoleEquations.MomentDistControlledDependence
