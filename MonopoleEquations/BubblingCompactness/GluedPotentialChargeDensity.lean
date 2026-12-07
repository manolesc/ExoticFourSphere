import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PiecewisePotentialGluing

variable {r s : ℕ}

theorem structureCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have : VectorField.lieBracket ℝ (Frame.flat.basisVector i) (Frame.flat.basisVector j) x = 0 := by
    have hv : ∀ a, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1 : ℝ) := fun a => rfl
    simp [VectorField.lieBracket, hv]
  simp [Frame.structureCoeff, this]

theorem continuousOn_fieldStrength_flat {U : Set RealFourSpace} (hU : IsOpen U) {B : GaugePotential r s} (hB : ContDiffOn ℝ ∞ B U)
    (m n : Fin 4) : ContinuousOn (fun y => fieldStrength Frame.flat B y m n) U := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => B z j) U := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hB
  have dd : ∀ i j, ContinuousOn (fun y => Frame.flat.directionalDeriv i (fun z => B z j) y) U := fun i j =>
    ((comp j).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have cj : ∀ j, ContinuousOn (fun z => B z j) U := fun j => (comp j).continuousOn
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (B y m) (B y n)) U :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have : (fun y => fieldStrength Frame.flat B y m n) = fun y => Frame.flat.directionalDeriv m (fun z => B z n) y -
      Frame.flat.directionalDeriv n (fun z => B z m) y + InfinitesimalGaugeAlgebra.bracket (B y m) (B y n) := by
    funext y
    show _ - _ + _ - ∑ k, Frame.flat.structureCoeff m n k y • B y k = _
    simp [structureCoeff_flat]
  rw [this]
  exact ((dd m n).sub (dd n m)).add hbr

theorem fieldStrength_eq_of_eventuallyEq (e : Frame) {A B : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] B) :
    fieldStrength e A x = fieldStrength e B x := by
  have hx : A x = B x := h.eq_of_nhds
  have hc : ∀ j, (fun y => A y j) =ᶠ[𝓝 x] (fun y => B y j) := fun j =>
    h.mono fun y hy => by dsimp only; rw [hy]
  unfold fieldStrength Frame.directionalDeriv
  simp only [hx, (hc _).fderiv_eq]

theorem gaugeTransform_eq_of_eventuallyEq (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') :
    gaugeTransform e g A x = gaugeTransform e g' A x := by
  have hx : g x = g' x := h.eq_of_nhds
  unfold gaugeTransform Frame.directionalDeriv
  simp only [hx, h.fderiv_eq]

theorem continuous_topologicalChargeDensity (f : GaugeFactor r s) : Continuous fun F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => topologicalChargeDensity f F := by
  unfold topologicalChargeDensity
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun α _ => ?_
  have hP : Continuous fun F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => selfDualComponents _ F a α :=
    ((piLpProj ℝ α).comp ((piLpProj (InfinitesimalGaugeAlgebra r s) a).comp (selfDualComponents (InfinitesimalGaugeAlgebra r s)))).continuous
  have hM : Continuous fun F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => antiSelfDualComponents _ F a α :=
    ((piLpProj ℝ α).comp ((piLpProj (InfinitesimalGaugeAlgebra r s) a).comp (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)))).continuous
  by_cases h : α.factor = f
  · simp only [h, if_true]; exact (hP.pow 2).sub (hM.pow 2)
  · simp only [h, if_false]; exact continuous_const

theorem continuousOn_flatTopologicalChargeDensity {U : Set RealFourSpace} (hU : IsOpen U) {B : GaugePotential r s} (hB : ContDiffOn ℝ ∞ B U) (f : GaugeFactor r s) :
    ContinuousOn (flatTopologicalChargeDensity f B) U := by
  have h : ContinuousOn (fun y => fieldStrength Frame.flat B y) U := by
    have : ∀ m, ContinuousOn (fun y => fieldStrength Frame.flat B y m) U := fun m =>
      (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.2 fun n => continuousOn_fieldStrength_flat hU hB m n)
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 this)
  exact (continuous_topologicalChargeDensity f).comp_continuousOn h

theorem norm_selfDualPart_and_antiSelfDualPart_le (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (M : ℝ) (hM : ∀ a b, ‖F a b‖ ≤ M) (a : Fin 3) :
    ‖selfDualComponents _ F a‖ ≤ 2 * M ∧ ‖antiSelfDualComponents _ F a‖ ≤ 2 * M := by
  fin_cases a <;> simp [selfDualComponents, antiSelfDualComponents, cotangentTensorEntry] <;>
    constructor <;> linarith [norm_add_le (F 0 1) (F 2 3), norm_sub_le (F 0 1) (F 2 3),
      norm_add_le (F 0 2) (F 3 1), norm_sub_le (F 0 2) (F 3 1), norm_add_le (F 0 3) (F 1 2),
      norm_sub_le (F 0 3) (F 1 2), hM 0 1, hM 2 3, hM 0 2, hM 3 1, hM 0 3, hM 1 2]

theorem abs_topologicalChargeDensity_le (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (M : ℝ) (hM : ∀ a b, ‖F a b‖ ≤ M) :
    |topologicalChargeDensity f F| ≤ 24 * Fintype.card (GaugeAlgebraBasisIndex r s) * M ^ 2 := by
  have h0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 0)
  have term : ∀ a α, |(if α.factor = f then (selfDualComponents _ F a α) ^ 2 - (antiSelfDualComponents _ F a α) ^ 2 else (0 : ℝ))|
      ≤ 8 * M ^ 2 := by
    intro a α
    obtain ⟨hp, hm⟩ := norm_selfDualPart_and_antiSelfDualPart_le F M hM a
    have h1 : |selfDualComponents _ F a α| ≤ 2 * M := le_trans (by simpa using PiLp.norm_apply_le (selfDualComponents _ F a) α) hp
    have h2 : |antiSelfDualComponents _ F a α| ≤ 2 * M := le_trans (by simpa using PiLp.norm_apply_le (antiSelfDualComponents _ F a) α) hm
    have h1' : (selfDualComponents _ F a α) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2' : (antiSelfDualComponents _ F a α) ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    split_ifs
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (selfDualComponents _ F a α), sq_nonneg (antiSelfDualComponents _ F a α)]
    · simp; positivity
  unfold topologicalChargeDensity
  calc _ ≤ ∑ a : Fin 3, |∑ α : GaugeAlgebraBasisIndex r s, (if α.factor = f then (selfDualComponents _ F a α) ^ 2 - (antiSelfDualComponents _ F a α) ^ 2
        else (0 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 3, ∑ α : GaugeAlgebraBasisIndex r s, 8 * M ^ 2 := by
        refine Finset.sum_le_sum fun a _ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        exact Finset.sum_le_sum fun α _ => term a α
    _ = _ := by simp; ring

theorem measureReal_ball_eq_pow_four_mul (x : RealFourSpace) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ball x R) = R ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume x hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]

end PiecewisePotentialGluing
end MonopoleEquations
