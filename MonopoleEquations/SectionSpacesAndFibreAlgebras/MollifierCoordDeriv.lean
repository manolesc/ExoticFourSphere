import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierJetNormSq
open scoped Topology ContDiff
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FirstOrderMollifierCommutator

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def coordVector (m : Fin 4) : RealFourSpace := EuclideanSpace.single m 1

def coordDeriv (m : Fin 4) (f : RealFourSpace → A) (x : RealFourSpace) : A := fderiv ℝ f x (coordVector m)

lemma norm_coordVector (m : Fin 4) : ‖coordVector m‖ = 1 := by simp [coordVector]

lemma coordDeriv_eq_apply_comp_fderiv (m : Fin 4) (f : RealFourSpace → A) :
    coordDeriv m f = (ContinuousLinearMap.apply ℝ A (coordVector m)) ∘ fderiv ℝ f := rfl

lemma eq_sum_smul_coordVector (u : RealFourSpace) : u = ∑ m, u m • coordVector m := by
  have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u
  simpa [coordVector] using this.symm

lemma continuousLinearMap_eq_sum_smulRight (L : RealFourSpace →L[ℝ] A) :
    L = ∑ m, (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).smulRight (L (coordVector m)) := by
  ext u
  conv_lhs => rw [eq_sum_smul_coordVector u]
  simp [map_sum, map_smul]

lemma norm_continuousLinearMap_le_sum (L : RealFourSpace →L[ℝ] A) : ‖L‖ ≤ ∑ m, ‖L (coordVector m)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => ?_
  conv_lhs => rw [eq_sum_smul_coordVector u]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  gcongr
  simpa using PiLp.norm_apply_le u m

lemma contDiff_fderiv_of_contDiff {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  (contDiff_infty_iff_fderiv.1 hf).2

lemma contDiff_coordDeriv {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (m : Fin 4) : ContDiff ℝ ∞ (coordDeriv m f) := by
  rw [coordDeriv_eq_apply_comp_fderiv]; exact (ContinuousLinearMap.apply ℝ A (coordVector m)).contDiff.comp (contDiff_fderiv_of_contDiff hf)

lemma coordDeriv_eq_zero_of_not_mem_tsupport {f : RealFourSpace → A} {x : RealFourSpace} (hx : x ∉ tsupport f) (m : Fin 4) : coordDeriv m f x = 0 := by
  have : fderiv ℝ f x = 0 := by
    by_contra h; exact hx (support_fderiv_subset ℝ h)
  simp [coordDeriv, this]

lemma tsupport_coordDeriv_subset (f : RealFourSpace → A) (m : Fin 4) : tsupport (coordDeriv m f) ⊆ tsupport f :=
  closure_minimal (fun x hx => by by_contra h; exact hx (coordDeriv_eq_zero_of_not_mem_tsupport h m)) (isClosed_tsupport f)

lemma hasCompactSupport_coordDeriv {f : RealFourSpace → A} (hf : HasCompactSupport f) (m : Fin 4) : HasCompactSupport (coordDeriv m f) :=
  hf.mono' ((subset_tsupport _).trans (tsupport_coordDeriv_subset f m))

lemma norm_apply_coordVector_le_one (m : Fin 4) : ‖ContinuousLinearMap.apply ℝ A (coordVector m)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
    simp only [ContinuousLinearMap.apply_apply]
    calc ‖L (coordVector m)‖ ≤ ‖L‖ * ‖coordVector m‖ := L.le_opNorm _
      _ = 1 * ‖L‖ := by rw [norm_coordVector]; ring

lemma iteratedFDeriv_coordDeriv {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (m : Fin 4) (j : ℕ) (x : RealFourSpace) :
    iteratedFDeriv ℝ j (coordDeriv m f) x = (ContinuousLinearMap.apply ℝ A (coordVector m)).compContinuousMultilinearMap
      (iteratedFDeriv ℝ j (fderiv ℝ f) x) := by
  rw [coordDeriv_eq_apply_comp_fderiv]
  exact ContinuousLinearMap.iteratedFDeriv_comp_left _ (contDiff_fderiv_of_contDiff hf).contDiffAt
    (by exact_mod_cast le_top)

lemma norm_iteratedFDeriv_coordDeriv_le {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (m : Fin 4) (j : ℕ) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖ ≤ ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  rw [iteratedFDeriv_coordDeriv hf, ← norm_iteratedFDeriv_fderiv]
  calc _ ≤ ‖ContinuousLinearMap.apply ℝ A (coordVector m)‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ := by gcongr; exact norm_apply_coordVector_le_one m
    _ = _ := one_mul _

lemma jetNormSq_coordDeriv_le {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (m : Fin 4) (k : ℕ) (x : RealFourSpace) :
    jetNormSq k (coordDeriv m f) x ≤ jetNormSq (k + 1) f x := by
  rw [jetNormSq_succ_eq_norm_sq_add_sum]
  have : ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖ ^ 2 ≤
      ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ (j + 1) f x‖ ^ 2 :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedFDeriv_coordDeriv_le hf m j x) 2
  unfold jetNormSq
  linarith [sq_nonneg ‖f x‖]

lemma norm_iteratedFDeriv_succ_le_sum {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ (j + 1) f x‖ ≤ ∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  refine (norm_continuousLinearMap_le_sum _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  have := (iteratedFDeriv ℝ j (coordDeriv m f) x).le_opNorm v
  rw [iteratedFDeriv_coordDeriv hf] at this ⊢
  simpa using this

lemma jetNormSq_succ_le {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : RealFourSpace) :
    jetNormSq (k + 1) f x ≤ ‖f x‖ ^ 2 + 4 * ∑ m, jetNormSq k (coordDeriv m f) x := by
  rw [jetNormSq_succ_eq_norm_sq_add_sum]
  unfold jetNormSq
  rw [Finset.sum_comm, Finset.mul_sum]
  gcongr with j _
  calc ‖iteratedFDeriv ℝ (j + 1) f x‖ ^ 2 ≤ (∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedFDeriv_succ_le_sum hf j x) 2
    _ ≤ (Finset.univ : Finset (Fin 4)).card * ∑ m, ‖iteratedFDeriv ℝ j (coordDeriv m f) x‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = _ := by simp

end
end FirstOrderMollifierCommutator
end MonopoleEquations
