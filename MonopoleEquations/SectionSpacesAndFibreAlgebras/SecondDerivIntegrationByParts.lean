import MonopoleEquations.SectionSpacesAndFibreAlgebras.LinearMapBasisExpansion
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderIntegralEstimate

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem integrable_of_continuousOn_of_eq_zero {K : Set RealFourSpace} (hK : IsCompact K) {g : RealFourSpace → ℝ} (hc : ContinuousOn g K)
    (h0 : ∀ x ∉ K, g x = 0) : Integrable g := by
  have := hc.integrableOn_compact (μ := volume) hK
  refine (integrableOn_iff_integrable_of_support_subset (fun x hx => ?_)).1 this
  by_contra h
  exact hx (h0 x h)

theorem integrable_mul_of_continuousOn {K : Set RealFourSpace} (hK : IsCompact K) {c h : RealFourSpace → ℝ} (hc : ContinuousOn c K)
    (hh : Continuous h) (h0 : ∀ x ∉ K, h x = 0) : Integrable (fun x => c x * h x) :=
  integrable_of_continuousOn_of_eq_zero hK (hc.mul hh.continuousOn) (fun x hx => by simp [h0 x hx])

theorem fderiv_eq_zero_of_notMem_tsupport {f : RealFourSpace → W} {x : RealFourSpace} (hx : x ∉ tsupport f) : fderiv ℝ f x = 0 := by
  by_contra h
  exact hx (support_fderiv_subset ℝ h)

theorem apply_eq_zero_of_notMem_tsupport {f : RealFourSpace → W} {x : RealFourSpace} (hx : x ∉ tsupport f) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

theorem contDiff_fderiv {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (m := ∞) (by simp)

theorem fderiv_fderiv_apply_comm {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) (x v w : RealFourSpace) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := ((contDiff_fderiv hf).differentiable (by simp)) x
  rw [fderiv_clm_apply hd (differentiableAt_const v), fderiv_clm_apply hd (differentiableAt_const w)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact ((contDiff_infty.1 hf 2).contDiffAt.isSymmSndFDerivAt (by simp)) w v

theorem integral_mul_fderiv_bilinear_eq_neg {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : RealFourSpace → ℝ}
    (hc : ContDiffOn ℝ ∞ c U) {f : RealFourSpace → W} (hf : ContDiff ℝ ∞ f) (hfK : tsupport f ⊆ K)
    (β : W →L[ℝ] W →L[ℝ] ℝ) (m n : RealFourSpace) :
    ∫ x, c x * (β (fderiv ℝ f x m) (fderiv ℝ f x n) +
        β (f x) (fderiv ℝ (fun y => fderiv ℝ f y n) x m)) =
      -∫ x, fderiv ℝ c x m * β (f x) (fderiv ℝ f x n) := by
  set g : RealFourSpace → ℝ := fun x => β (f x) (fderiv ℝ f x n) with hgdef
  have hu : ContDiff ℝ ∞ (fun y => fderiv ℝ f y n) := (contDiff_fderiv hf).clm_apply contDiff_const
  have hg : ContDiff ℝ ∞ g := (β.contDiff.comp hf).clm_apply hu
  have hgd : ∀ x, fderiv ℝ g x m = β (fderiv ℝ f x m) (fderiv ℝ f x n) +
      β (f x) (fderiv ℝ (fun y => fderiv ℝ f y n) x m) := by
    intro x
    have h1 : DifferentiableAt ℝ (fun y => β (f y)) x :=
      (β.contDiff.comp hf).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y n) x := hu.differentiable (by simp) x
    rw [hgdef, fderiv_clm_apply h1 h2]
    have h3 : fderiv ℝ (fun y => β (f y)) x = β.comp (fderiv ℝ f x) :=
      (β.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [h3]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    ring
  have hsupp : tsupport g ⊆ K := by
    refine subset_trans (closure_mono fun x hx => ?_) hfK
    intro h0
    exact hx (by simp [hgdef, h0])
  have hcK : ContinuousOn c K := hc.continuousOn.mono hKU
  have hc'K : ContinuousOn (fun x => fderiv ℝ c x m) K :=
    ((hc.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).mono hKU
  have hg0 : ∀ x ∉ K, g x = 0 := fun x hx => apply_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
  have hgd0 : ∀ x ∉ K, fderiv ℝ g x m = 0 := fun x hx => by
    rw [fderiv_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))]; rfl
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := c) (g := g)
    (v := m) (integrable_mul_of_continuousOn hK hc'K hg.continuous hg0)
    (integrable_mul_of_continuousOn hK hcK (hg.continuous_fderiv (by simp) |>.clm_apply continuous_const) hgd0)
    (integrable_mul_of_continuousOn hK hcK hg.continuous hg0)
    (fun x hx => (hc.contDiffAt (hU.mem_nhds (hKU (hsupp hx)))).differentiableAt (by simp))
    (fun x _ => hg.differentiable (by simp) x)
  simp_rw [← hgd]
  exact key

theorem exists_norm_sq_le_mul_sum_apply_frame {K U : Set RealFourSpace} (e : Frame) (hK : IsCompact K) (hKU : K ⊆ U) (he : e.IsSmoothOn U) :
    ∃ A, 0 ≤ A ∧ ∀ x ∈ K, ∀ L : RealFourSpace →L[ℝ] W, ‖L‖ ^ 2 ≤ A * ∑ i, ‖L (e x (basisVector i))‖ ^ 2 := by
  have hc : ContinuousOn (fun x => (e x).inverse) K := by
    intro x hx
    obtain ⟨N, hN⟩ := he.isInvertible x (hKU hx)
    have h1 : ContinuousAt e x :=
      he.contDiffOn.continuousOn.continuousAt (he.isOpen.mem_nhds (hKU hx))
    have h2 : ContinuousAt ContinuousLinearMap.inverse (e x) := by
      rw [← hN]; exact (contDiffAt_map_inverse (n := 0) N).continuousAt
    exact (h2.comp h1).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨4 * B ^ 2, by positivity, fun x hx L => ?_⟩
  obtain ⟨N, hN⟩ := he.isInvertible x (hKU hx)
  have hLe : L = (L.comp (e x)).comp (e x).inverse := by
    rw [← hN, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.comp_assoc,
      ContinuousLinearEquiv.coe_comp_coe_symm, ContinuousLinearMap.comp_id]
  have h1 : ‖L‖ ≤ (∑ i, ‖L (e x (basisVector i))‖) * B := by
    calc ‖L‖ = ‖(L.comp (e x)).comp (e x).inverse‖ := by rw [← hLe]
      _ ≤ ‖L.comp (e x)‖ * ‖(e x).inverse‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (∑ i, ‖L (e x (basisVector i))‖) * B := by
        apply mul_le_mul (opNorm_le_sum_norm_basisVector _) (hB x hx) (norm_nonneg _)
        exact Finset.sum_nonneg fun i _ => norm_nonneg _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 4 => ‖L (e x (basisVector i))‖)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : ‖L‖ ^ 2 ≤ ((∑ i, ‖L (e x (basisVector i))‖) * B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ‖L‖ ^ 2 ≤ (∑ i, ‖L (e x (basisVector i))‖) ^ 2 * B ^ 2 := by rw [← mul_pow]; exact h3
    _ ≤ (4 * ∑ i, ‖L (e x (basisVector i))‖ ^ 2) * B ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); exact_mod_cast h2
    _ = 4 * B ^ 2 * ∑ i, ‖L (e x (basisVector i))‖ ^ 2 := by ring

theorem sum_sum_sum_sum_eq_sum_prod (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, ∑ m, ∑ n, F i j m n = ∑ k : Fin 4 × Fin 4 × Fin 4 × Fin 4, F k.1 k.2.1 k.2.2.1 k.2.2.2 := by
  simp [Fintype.sum_prod_type]

theorem integrable_and_integral_sum_sum_sum_sum (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → RealFourSpace → ℝ) (hF : ∀ i j m n, Integrable (F i j m n)) :
    Integrable (fun x => ∑ i, ∑ j, ∑ m, ∑ n, F i j m n x) ∧
    ∫ x, ∑ i, ∑ j, ∑ m, ∑ n, F i j m n x = ∑ i, ∑ j, ∑ m, ∑ n, ∫ x, F i j m n x := by
  have e : (fun x => ∑ i, ∑ j, ∑ m, ∑ n, F i j m n x) =
      fun x => ∑ k : Fin 4 × Fin 4 × Fin 4 × Fin 4, F k.1 k.2.1 k.2.2.1 k.2.2.2 x :=
    funext fun x => sum_sum_sum_sum_eq_sum_prod (fun i j m n => F i j m n x)
  rw [e, sum_sum_sum_sum_eq_sum_prod (fun i j m n => ∫ x, F i j m n x)]
  exact ⟨integrable_finsetSum _ fun k _ => hF _ _ _ _,
    integral_finsetSum _ fun k _ => hF _ _ _ _⟩

end FirstOrderIntegralEstimate
end MonopoleEquations
