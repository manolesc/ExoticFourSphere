import MonopoleEquations.WeightedAnalysis.FiberWarpLogDerivativeBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelOperatorWeights

theorem isScaledDerivBounded_prodMk [Fact ScaledDerivBoundedCalculus] {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
    [NormedSpace ℝ A'] {p : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded p g) : IsScaledDerivBounded p (fun z => (f z, g z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A).2.2.2.2.2.2.1 p f g hf hg
theorem isScaledDerivBoundedFamily_mul [Fact ScaledDerivBoundedCalculus] {a b : ℝ → ℂ → ℝ} {p : ℝ} (ha : IsScaledDerivBoundedFamily 0 a) (hb : IsScaledDerivBoundedFamily p b) :
    IsScaledDerivBoundedFamily p (fun t z => a t z * b t z) := by simpa using isScaledDerivBoundedFamily_smul_of_zero ha hb

section
variable [Fact FieldComponentProperties]
theorem exists_continuousLinearMap_eq_fieldDiagonal : ∃ L : ℝ × ℝ × ℝ →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ q, L q = fieldDiagonal q.1 q.2.1 q.2.2 :=
  (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem exists_continuousLinearMap_eq_fieldInfinitesimalAction : ∃ L : GaugeAlgebra →L[ℝ] FieldSpace →L[ℝ] FieldSpace, ∀ ξ, L ξ = fieldInfinitesimalAction ξ :=
  (Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem fieldInfinitesimalAction_smul (c : ℝ) (ξ : GaugeAlgebra) : fieldInfinitesimalAction (c • ξ) = c • fieldInfinitesimalAction ξ := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_eq_fieldInfinitesimalAction; rw [← hL, ← hL, map_smul]
theorem fieldDiagonal_mul_left (c a b d : ℝ) : fieldDiagonal (c * a) (c * b) (c * d) = c • fieldDiagonal a b d := by
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_eq_fieldDiagonal
  have h1 := hL (c * a, c * b, c * d); have h2 := hL (a, b, d)
  simp only at h1 h2
  rw [← h1, ← h2, ← map_smul]; rfl
end

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus]
theorem isScaledDerivBounded_one_sub_cutoff_mul_tanh_re [Fact WeightClassProperties] : IsScaledDerivBounded 0 (fun z => (1 - diskCutoff z) * Real.tanh z.re / 2) :=
  isScaledDerivBounded_congr (isScaledDerivBounded_zero_smul isScaledDerivBounded_one_sub_cutoff (isScaledDerivBounded_tanh_re.smul (1 / 2))) fun z _ => by simp; ring
theorem isScaledDerivBounded_one_sub_cutoff_mul_tanh_im [Fact WeightClassProperties] : IsScaledDerivBounded 0 (fun z => (1 - diskCutoff z) * Real.tanh z.im / 2) :=
  isScaledDerivBounded_congr (isScaledDerivBounded_zero_smul isScaledDerivBounded_one_sub_cutoff (isScaledDerivBounded_tanh_im.smul (1 / 2))) fun z _ => by simp; ring

theorem isScaledDerivBounded_lengthScale_mul_cutoff_mul_div_sq (φ : ℂ →L[ℝ] ℝ) (hφ : IsScaledDerivBounded 0 (fun z => φ z / ‖z‖)) :
    IsScaledDerivBounded 0 (fun z => lengthScale z * diskCutoff z * φ z / ‖z‖ ^ 2) := by
  refine isScaledDerivBounded_of_eqOn_open_cover (O := {z | ‖z‖ < 1 / 2}) (O' := {z | 1 < ‖z‖}) (g := fun z => φ z / ‖z‖) (g' := fun _ => (0 : ℝ))
    ?_ (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    ⟨4, fun z _ h => ?_⟩ (fun z hz => ?_) (fun z hz => ?_) hφ (isScaledDerivBounded_const _)
  · refine ((isWeight_lengthScale.contDiffOn.mul contDiff_cutoff.contDiffOn).mul φ.contDiff.contDiffOn).div
      (contDiff_norm_sq ℝ).contDiffOn fun z hz => ?_
    have : z ≠ 0 := hz
    positivity
  · rcases norm_lt_or_one_lt_of_four_lt_slowWeight h with h | h
    · left; show ‖z‖ < 1 / 2; linarith
    · right; exact h
  · have hz' : ‖z‖ < 1 / 2 := hz
    by_cases h0 : z = 0
    · subst h0; simp
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr h0
      have h1 : lengthScale z = ‖z‖ := ((lengthScale_slowWeight_bounds_of_mem_puncturedPlane h0).2.2 hz'.le).1
      have h2 : diskCutoff z = 1 := (cutoff_mem_unitInterval_and_support z).2.2.1 hz'.le
      simp only [h1, h2]; field_simp
  · simp [(cutoff_mem_unitInterval_and_support z).2.2.2 (le_of_lt (show 1 < ‖z‖ from hz))]
end
end ModelOperatorWeights
end MonopoleEquations
