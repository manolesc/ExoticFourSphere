import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormSqContinuity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimate

theorem infty_add_one_le : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

abbrev coordVector (m : Fin 4) : RealFourSpace := EuclideanSpace.single m 1

def coordDeriv (m : Fin 4) (f : RealFourSpace → A) (y : RealFourSpace) : A := fderiv ℝ f y (coordVector m)

def projSMulRightL (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (m : Fin 4) : A →L[ℝ] (RealFourSpace →L[ℝ] A) :=
  ContinuousLinearMap.smulRightL ℝ RealFourSpace A (EuclideanSpace.proj m)

theorem projSMulRightL_apply (m : Fin 4) (a : A) (v : RealFourSpace) : projSMulRightL A m a v = v m • a := rfl

theorem fderiv_eq_sum_projSMulRightL_coordDeriv (f : RealFourSpace → A) (y : RealFourSpace) : fderiv ℝ f y = ∑ m, projSMulRightL A m (coordDeriv m f y) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.sum_apply]
  simp only [projSMulRightL_apply, coordDeriv]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [map_sum, map_smul]

theorem coordDeriv_eq_apply_comp_fderiv (m : Fin 4) (f : RealFourSpace → A) : coordDeriv m f = (ContinuousLinearMap.apply ℝ A (coordVector m)) ∘ fderiv ℝ f := rfl

theorem contDiff_coordDeriv {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (m : Fin 4) : ContDiff ℝ ∞ (coordDeriv m f) := by
  rw [coordDeriv_eq_apply_comp_fderiv]; exact (ContinuousLinearMap.apply ℝ A (coordVector m)).contDiff.comp (hf.fderiv_right infty_add_one_le)

theorem jetNormSq_coordDeriv_le_succ {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (k : ℕ) (m : Fin 4) (x : RealFourSpace) :
    jetNormSq k (coordDeriv m f) x ≤ jetNormSq (k + 1) f x := by
  rw [jetNormSq_succ]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  unfold jetNormSq
  refine Finset.sum_le_sum fun j _ => ?_
  have hL : ‖ContinuousLinearMap.apply ℝ A (coordVector m)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
    simpa [coordVector, PiLp.norm_single] using g.le_opNorm (coordVector m)
  have h1 := (ContinuousLinearMap.apply ℝ A (coordVector m)).norm_iteratedFDeriv_comp_left (x := x)
    (hf.fderiv_right infty_add_one_le).contDiffAt (natCast_le_infty j)
  rw [coordDeriv_eq_apply_comp_fderiv]
  have h2 : ‖iteratedFDeriv ℝ j (⇑(ContinuousLinearMap.apply ℝ A (coordVector m)) ∘ fderiv ℝ f) x‖ ≤
      ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ :=
    h1.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

theorem exists_jetNormSq_fderiv_le_sum_coordDeriv (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → A, ContDiff ℝ ∞ f → ∀ x,
    jetNormSq k (fderiv ℝ f) x ≤ C * ∑ m, jetNormSq k (coordDeriv m f) x := by
  set B := ∑ m, ‖projSMulRightL A m‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨4 * B ^ 2, by positivity, fun f hf x => ?_⟩
  have hfe : fderiv ℝ f = fun y => ∑ m, (⇑(projSMulRightL A m) ∘ coordDeriv m f) y := funext (fderiv_eq_sum_projSMulRightL_coordDeriv f)
  have hpt : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ ^ 2 ≤
      4 * B ^ 2 * ∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖ ^ 2 := by
    intro j _
    rw [hfe, iteratedFDeriv_fun_sum_apply (fun m _ => ((projSMulRightL A m).contDiff.comp (contDiff_coordDeriv hf m)).contDiffAt.of_le (natCast_le_infty j))]
    have h1 : ‖∑ m, iteratedFDeriv ℝ j (⇑(projSMulRightL A m) ∘ coordDeriv m f) x‖ ≤ B * ∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      refine ((projSMulRightL A m).norm_iteratedFDeriv_comp_left (contDiff_coordDeriv hf m).contDiffAt (natCast_le_infty j)).trans ?_
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun m => ‖projSMulRightL A m‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ m)) (norm_nonneg _)
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun m => ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    calc ‖∑ m, iteratedFDeriv ℝ j (⇑(projSMulRightL A m) ∘ coordDeriv m f) x‖ ^ 2
        ≤ (B * ∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = B ^ 2 * (∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖) ^ 2 := by ring
      _ ≤ B ^ 2 * (4 * ∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
      _ = _ := by ring
  unfold jetNormSq
  calc _ ≤ ∑ j ∈ Finset.range (k + 1), 4 * B ^ 2 * ∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖ ^ 2 :=
        Finset.sum_le_sum fun j hj => hpt j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm

theorem exists_jetNormSq_succ_le_sum_coordDeriv (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → A, ContDiff ℝ ∞ f → ∀ x,
    jetNormSq (k + 1) f x ≤ jetNormSq 0 f x + C * ∑ m, jetNormSq k (coordDeriv m f) x := by
  obtain ⟨C, hC, h⟩ := exists_jetNormSq_fderiv_le_sum_coordDeriv (A := A) k
  exact ⟨C, hC, fun f hf x => by rw [jetNormSq_succ, jetNormSq_zero]; linarith [h f hf x]⟩

end FirstOrderOperatorEstimate
end MonopoleEquations
