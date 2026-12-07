import MonopoleEquations.BubblingCompactness.JetDensityInequalities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeDensity

variable {r s : ℕ}

theorem bracket_swap_eq_neg (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket η ξ = -InfinitesimalGaugeAlgebra.bracket ξ η := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply]
  rw [← map_neg]; congr 1; abel

theorem structureCoeff_swap (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  unfold Frame.structureCoeff
  rw [VectorField.lieBracket_swap]
  simp

theorem fieldStrength_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  show _ - _ + _ - ∑ k, e.structureCoeff j i k x • A x k = -(_ - _ + _ - ∑ k, e.structureCoeff i j k x • A x k)
  simp only [structureCoeff_swap e i j, neg_smul, Finset.sum_neg_distrib, bracket_swap_eq_neg (A x i)]
  abel

theorem sum_norm_sq_eq_selfDual_add_antiSelfDual (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hF : ∀ i j, F j i = -F i j) :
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

theorem sum_topologicalChargeDensity_eq (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    ∑ f, topologicalChargeDensity f F = ‖selfDualComponents _ F‖ ^ 2 - ‖antiSelfDualComponents _ F‖ ^ 2 := by
  unfold topologicalChargeDensity
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := GaugeFactor r s), Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]

theorem abs_topologicalChargeDensity_le (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    |topologicalChargeDensity f F| ≤ ‖selfDualComponents _ F‖ ^ 2 + ‖antiSelfDualComponents _ F‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  unfold topologicalChargeDensity
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
  split_ifs
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (selfDualComponents _ F a α), sq_nonneg (antiSelfDualComponents _ F a α)]
  · simp; positivity

theorem det_eq_det_matrixEntry (O : RealFourSpace →L[ℝ] RealFourSpace) : O.det = (Matrix.of fun m i => matrixEntry O m i).det := by
  show LinearMap.det (O : RealFourSpace →ₗ[ℝ] RealFourSpace) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  congr 1

theorem abs_matrixEntry_le_norm (O : RealFourSpace →L[ℝ] RealFourSpace) (m i : Fin 4) : |matrixEntry O m i| ≤ ‖O‖ := by
  unfold matrixEntry
  calc |O (EuclideanSpace.single i 1) m| ≤ ‖O (EuclideanSpace.single i 1)‖ := by
        simpa using PiLp.norm_apply_le (O (EuclideanSpace.single i 1)) m
    _ ≤ ‖O‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ := O.le_opNorm _
    _ = ‖O‖ := by simp

theorem abs_det_le_norm_pow (O : RealFourSpace →L[ℝ] RealFourSpace) : |O.det| ≤ 24 * ‖O‖ ^ 4 := by
  rw [det_eq_det_matrixEntry]
  have := Matrix.det_le (A := Matrix.of fun m i => matrixEntry O m i) (abv := AbsoluteValue.abs)
    (x := ‖O‖) (fun m i => by simpa using abs_matrixEntry_le_norm O m i)
  simpa [Nat.factorial] using this

theorem det_coframe_mul_det (e : Frame) (x : RealFourSpace) (h : (e x).IsInvertible) :
    (e.coframe x).det * (e x).det = 1 := by
  have : e.coframe x ∘L e x = ContinuousLinearMap.id ℝ RealFourSpace :=
    ContinuousLinearMap.IsInvertible.inverse_comp_self h
  have h2 : ((e.coframe x : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (e x : RealFourSpace →ₗ[ℝ] RealFourSpace)) = LinearMap.id := by
    exact LinearMap.ext fun v => by simpa using congrArg (fun f => f v) this
  show LinearMap.det (e.coframe x : RealFourSpace →ₗ[ℝ] RealFourSpace) * LinearMap.det (e x : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1
  rw [← LinearMap.det_comp, h2, LinearMap.det_id]

def fieldStrengthNormSq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : ℝ := ∑ i, ∑ j, ‖fieldStrength e A x i j‖ ^ 2

theorem fieldStrengthNormSq_nonneg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ fieldStrengthNormSq e A x := by
  unfold fieldStrengthNormSq; positivity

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

theorem continuousOn_fieldStrength {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) (m n : Fin 4) : ContinuousOn (fun y => fieldStrength e A y m n) W := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) W := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have cj : ∀ j, ContinuousOn (fun z => A z j) W := fun j => (comp j).continuousOn
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (A y m) (A y n)) W :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have hs : ContinuousOn (fun y => ∑ k, e.structureCoeff m n k y • A y k) W :=
    continuousOn_finset_sum _ fun k _ => (continuousOn_structureCoeff he m n k).smul (cj k)
  exact (((continuousOn_directionalDeriv he (comp n) m).sub (continuousOn_directionalDeriv he (comp m) n)).add hbr).sub hs

theorem continuousOn_fieldStrengthNormSq {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fieldStrengthNormSq e A) W := by
  unfold fieldStrengthNormSq
  exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    ((continuousOn_fieldStrength he hA i j).norm).pow 2

theorem flat_isSmoothOn (W : Set RealFourSpace) (hW : IsOpen W) : Frame.flat.IsSmoothOn W :=
  ⟨hW, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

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

theorem continuousOn_flatTopologicalChargeDensity {W : Set RealFourSpace} (hW : IsOpen W) {B : GaugePotential r s} (hB : ContDiffOn ℝ ∞ B W)
    (f : GaugeFactor r s) : ContinuousOn (flatTopologicalChargeDensity f B) W := by
  have h : ContinuousOn (fun y => fieldStrength Frame.flat B y) W := by
    have : ∀ m, ContinuousOn (fun y => fieldStrength Frame.flat B y m) W := fun m =>
      (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.2 fun n => continuousOn_fieldStrength (flat_isSmoothOn W hW) hB m n)
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 this)
  exact (continuous_topologicalChargeDensity f).comp_continuousOn h

theorem isOpen_annulus (z : RealFourSpace) (c d : ℝ) : IsOpen (annulus z c d) :=
  isOpen_ball.sdiff isClosed_closedBall

theorem measurableSet_annulus (z : RealFourSpace) (c d : ℝ) : MeasurableSet (annulus z c d) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem annulus_subset_annulus {z : RealFourSpace} {c d c' d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) : annulus z c' d' ⊆ annulus z c d :=
  fun y ⟨h1, h2⟩ => ⟨ball_subset_ball hd h1, fun h => h2 (closedBall_subset_closedBall hc h)⟩

theorem integrableOn_annulus_of_continuousOn {F : Type} [NormedAddCommGroup F] {f : RealFourSpace → F} {z : RealFourSpace} {c d c' d' : ℝ}
    (hf : ContinuousOn f (annulus z c d)) (hc : c < c') (hd : d' < d) : IntegrableOn f (annulus z c' d') := by
  have hK : IsCompact (closedBall z d' \ ball z c') := (isCompact_closedBall z d').diff isOpen_ball
  have hKs : closedBall z d' \ ball z c' ⊆ annulus z c d := by
    intro y ⟨h1, h2⟩
    rw [mem_closedBall] at h1; rw [mem_ball, not_lt] at h2
    exact ⟨mem_ball.2 (by linarith), fun h => by rw [mem_closedBall] at h; linarith⟩
  refine ((hf.mono hKs).integrableOn_compact hK).mono_set ?_
  intro y ⟨h1, h2⟩
  rw [mem_ball] at h1; rw [mem_closedBall, not_le] at h2
  exact ⟨mem_closedBall.2 h1.le, fun h => by rw [mem_ball] at h; linarith⟩

end TopologicalChargeDensity
end MonopoleEquations
