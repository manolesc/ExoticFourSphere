import MonopoleEquations.BubblingCompactness.BubbleLimitStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyDensityLimit

variable {r s : ℕ}

theorem bracket_skew (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket η ξ = -InfinitesimalGaugeAlgebra.bracket ξ η := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply]
  rw [← map_neg]; congr 1; abel

theorem structureCoeff_skew (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  unfold Frame.structureCoeff
  rw [VectorField.lieBracket_swap]
  simp

theorem fieldStrength_skew (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  show _ - _ + _ - ∑ k, e.structureCoeff j i k x • A x k = -(_ - _ + _ - ∑ k, e.structureCoeff i j k x • A x k)
  simp only [structureCoeff_skew e i j, neg_smul, Finset.sum_neg_distrib, bracket_skew (A x i)]
  abel

theorem sum_norm_sq_eq_selfDualPart_add_antiSelfDualPart (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hF : ∀ i j, F j i = -F i j) :
    ∑ i, ∑ j, ‖F i j‖ ^ 2 = ‖selfDualComponents _ F‖ ^ 2 + ‖antiSelfDualComponents _ F‖ ^ 2 := by
  have h0 : ∀ i, F i i = 0 := fun i => by
    have := hF i i; have h2 : (2 : ℝ) • F i i = 0 := by rw [two_smul]; nth_rw 1 [this]; abel
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have hn : ∀ i j, ‖F j i‖ = ‖F i j‖ := fun i j => by rw [hF, norm_neg]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four, selfDualComponents, antiSelfDualComponents, piLpCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, cotangentTensorEntry,
    ContinuousLinearMap.coe_comp', Function.comp_apply, piLpProj_apply]
  simp only [Fin.sum_univ_three, piLpCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply, piLpProj_apply]
  have p : ∀ u v : InfinitesimalGaugeAlgebra r s, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have h1 := p (F 0 1) (F 2 3); have h2 := p (F 0 2) (F 3 1); have h3 := p (F 0 3) (F 1 2)
  simp only [h0, norm_zero, hn 0 1, hn 0 2, hn 0 3, hn 1 2, hn 2 3, hn 1 3] at h1 h2 h3 ⊢
  linarith

theorem factorInner_self_nonneg (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) : 0 ≤ factorInner f ξ ξ := by
  unfold factorInner
  refine Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

theorem sum_factorInner_self (ξ : InfinitesimalGaugeAlgebra r s) : ∑ f, factorInner f ξ ξ = ‖ξ‖ ^ 2 := by
  unfold factorInner
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [sq]

theorem factorNormSq_nonneg (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w :=
  Finset.sum_nonneg fun a _ => factorInner_self_nonneg f (w a)

theorem sum_factorNormSq (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ∑ f, factorNormSq f w = ‖w‖ ^ 2 := by
  unfold factorNormSq
  rw [Finset.sum_comm, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => sum_factorInner_self (w a)

theorem continuousOn_coframe {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) : ContinuousOn e.coframe W := by
  intro x hx
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  have h1 : ContinuousAt e x := (he.contDiffOn.continuousOn.continuousAt (he.isOpen.mem_nhds hx))
  have h2 : ContinuousAt ContinuousLinearMap.inverse (e x) := by
    rw [← hL]; exact (contDiffAt_map_inverse (n := 0) L).continuousAt
  exact (h2.comp h1).continuousWithinAt

theorem contDiffOn_basisVector {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) W :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem continuousOn_directionalDeriv {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : RealFourSpace → F} (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContinuousOn (e.directionalDeriv i f) W :=
  (hf.continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i).continuousOn

theorem continuousOn_structureCoeff {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i j k : Fin 4) :
    ContinuousOn (e.structureCoeff i j k) W := by
  have hl : ContinuousOn (fun y => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) y) W := by
    simp only [VectorField.lieBracket]
    exact (continuousOn_directionalDeriv he (contDiffOn_basisVector he j) i).sub (continuousOn_directionalDeriv he (contDiffOn_basisVector he i) j)
  exact (continuous_apply k).comp_continuousOn
    ((PiLp.continuous_ofLp 2 _).comp_continuousOn ((continuousOn_coframe he).clm_apply hl))

theorem continuousOn_fieldStrength_apply {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) (m n : Fin 4) : ContinuousOn (fun y => fieldStrength e A y m n) W := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) W := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have cj : ∀ j, ContinuousOn (fun z => A z j) W := fun j => (comp j).continuousOn
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (A y m) (A y n)) W :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have hs : ContinuousOn (fun y => ∑ k, e.structureCoeff m n k y • A y k) W :=
    continuousOn_finsetSum _ fun k _ => (continuousOn_structureCoeff he m n k).smul (cj k)
  exact (((continuousOn_directionalDeriv he (comp n) m).sub (continuousOn_directionalDeriv he (comp m) n)).add hbr).sub hs

theorem continuousOn_fieldStrength {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fieldStrength e A) W := by
  have : ∀ m, ContinuousOn (fun y => fieldStrength e A y m) W := fun m =>
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun n => continuousOn_fieldStrength_apply he hA m n)
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 this)

theorem continuous_factorNormSq (f : GaugeFactor r s) : Continuous (factorNormSq f : SelfDualTensor (InfinitesimalGaugeAlgebra r s) → ℝ) := by
  unfold factorNormSq factorInner
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun α _ => ?_
  have h : Continuous fun w : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => w a α :=
    ((piLpProj ℝ α).comp (piLpProj (InfinitesimalGaugeAlgebra r s) a)).continuous
  split_ifs
  · exact h.mul h
  · exact continuous_const

theorem continuousOn_factorNormSq_antiSelfDualFieldStrength (f : GaugeFactor r s) {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fun y => factorNormSq f (antiSelfDualFieldStrength e A y)) W :=
  (continuous_factorNormSq f).comp_continuousOn ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (continuousOn_fieldStrength he hA))

theorem continuousOn_sum_norm_fieldStrength_sq {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fun y => ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) W :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((continuousOn_fieldStrength_apply he hA i j).norm).pow 2

theorem det_ne_zero_of_isSmoothOn {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {x : RealFourSpace} (hx : x ∈ W) :
    (e x).det ≠ 0 := by
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  rw [← hL]
  exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

theorem continuousOn_volumeDensity {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) : ContinuousOn e.volumeDensity W :=
  ((ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn).abs).inv₀
    fun x hx => abs_ne_zero.2 (det_ne_zero_of_isSmoothOn he hx)

theorem antiSelfDualEnergyDensity_eq_sum_factorNormSq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : antiSelfDualEnergyDensity e A x = ∑ f, factorNormSq f (antiSelfDualFieldStrength e A x) := by
  rw [sum_factorNormSq]; rfl

theorem flatFieldStrengthNormSq_eq (A : GaugePotential r s) (y : RealFourSpace) :
    flatFieldStrengthNormSq A y = ‖selfDualFieldStrength Frame.flat A y‖ ^ 2 + ‖antiSelfDualFieldStrength Frame.flat A y‖ ^ 2 :=
  sum_norm_sq_eq_selfDualPart_add_antiSelfDualPart _ (fieldStrength_skew Frame.flat A y)

theorem antiSelfDualEnergyDensity_flat_le (A : GaugePotential r s) (y : RealFourSpace) : antiSelfDualEnergyDensity Frame.flat A y ≤ flatFieldStrengthNormSq A y := by
  rw [flatFieldStrengthNormSq_eq]; unfold antiSelfDualEnergyDensity; nlinarith [sq_nonneg ‖selfDualFieldStrength Frame.flat A y‖]

theorem antiSelfDualEnergyDensity_nonneg (e : Frame) (A : GaugePotential r s) (y : RealFourSpace) : 0 ≤ antiSelfDualEnergyDensity e A y := by
  unfold antiSelfDualEnergyDensity; positivity

theorem factorNormSq_antiSelfDualFieldStrength_flat_le (f : GaugeFactor r s) (A : GaugePotential r s) (y : RealFourSpace) :
    factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) ≤ flatFieldStrengthNormSq A y := by
  have h1 : factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) ≤ ∑ g, factorNormSq g (antiSelfDualFieldStrength Frame.flat A y) :=
    Finset.single_le_sum (f := fun g => factorNormSq g (antiSelfDualFieldStrength Frame.flat A y)) (fun g _ => factorNormSq_nonneg g _)
      (Finset.mem_univ f)
  rw [← antiSelfDualEnergyDensity_eq_sum_factorNormSq] at h1
  exact h1.trans (antiSelfDualEnergyDensity_flat_le A y)

theorem flat_isSmoothOn (U : Set RealFourSpace) (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem volumeDensity_flat (y : RealFourSpace) : Frame.flat.volumeDensity y = 1 := by
  simp [Frame.volumeDensity, Frame.flat, ContinuousLinearMap.det]

end EnergyDensityLimit
end MonopoleEquations
