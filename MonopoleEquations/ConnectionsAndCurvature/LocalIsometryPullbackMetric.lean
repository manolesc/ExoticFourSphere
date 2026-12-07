import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryOrthogonalMatrix
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LocalIsometryFrameChange

variable {e e' e'' : Frame} {U U' U'' : Set RealFourSpace} {ψ ψ' : RealFourSpace → RealFourSpace} {O O' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
  {x : RealFourSpace}

theorem frameChange_eq_coframe_comp_fderiv (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) :
    O x = e'.coframe (ψ x) ∘L (fderiv ℝ ψ x ∘L e x) := by
  rw [h.fderiv_comp_frame_eq x hx]
  ext1 v
  simp [h.target_smoothOn.coframe_apply_frame (h.mapsTo hx)]

theorem contDiffOn_frameChange (h : e.IsLocalIsometry U e' U' ψ O) : ContDiffOn ℝ ∞ O U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => e'.coframe (ψ x)) U := h.target_smoothOn.contDiffOn_coframe.comp h.contDiffOn h.mapsTo
  have h2 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ ψ x) U :=
    h.contDiffOn.fderiv_of_isOpen h.source_smoothOn.isOpen (m := ∞) (by simp)
  exact (h1.clm_comp (h2.clm_comp h.source_smoothOn.contDiffOn)).congr fun x hx => frameChange_eq_coframe_comp_fderiv h hx

theorem contDiffOn_frameChange_coord (h : e.IsLocalIsometry U e' U' ψ O) (m j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) m) U := by
  have := (contDiffOn_frameChange h).clm_apply
    (contDiffOn_const (c := (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)))
  exact (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).contDiff.comp_contDiffOn this

theorem fderiv_basisVector_eq (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i : Fin 4) :
    fderiv ℝ ψ x (e.basisVector i x) = e' (ψ x) (O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) := by
  show fderiv ℝ ψ x (e x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) = _
  rw [← ContinuousLinearMap.comp_apply, h.fderiv_comp_frame_eq x hx]
  rfl

theorem directionalDeriv_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A}
    (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (hf : DifferentiableAt ℝ f (ψ x)) (i : Fin 4) :
    e.directionalDeriv i (fun y => f (ψ y)) x
      = ∑ j, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) j • e'.directionalDeriv j f (ψ x) := by
  have hψ : DifferentiableAt ℝ ψ x := h.source_smoothOn.differentiableAt h.contDiffOn hx
  rw [Frame.directionalDeriv_comp hf hψ]
  show fderiv ℝ f (ψ x) (fderiv ℝ ψ x (e.basisVector i x)) = _
  rw [fderiv_basisVector_eq h hx, Frame.apply_eq_sum_basisVector, map_sum]
  simp only [map_smul]
  rfl

theorem det_fderiv_mul_det_eq (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) :
    (fderiv ℝ ψ x).det * (e x).det = (e' (ψ x)).det * (O x).det := by
  have := congrArg ContinuousLinearMap.det (h.fderiv_comp_frame_eq x hx)
  simpa [ContinuousLinearMap.det, LinearMap.det_comp] using this

theorem volumeDensity_eq_abs_det_mul (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) :
    e.volumeDensity x = |(fderiv ℝ ψ x).det| * e'.volumeDensity (ψ x) := by
  have hd := congrArg abs (det_fderiv_mul_det_eq h hx)
  rw [abs_mul, abs_mul, abs_det_eq_one_of_norm_map (h.norm_frameChange_apply x hx), mul_one] at hd
  have ha : |(e x).det| ≠ 0 := abs_ne_zero.2 (h.source_smoothOn.det_ne_zero hx)
  have hb : |(e' (ψ x)).det| ≠ 0 := abs_ne_zero.2 (h.target_smoothOn.det_ne_zero (h.mapsTo hx))
  rw [show |(fderiv ℝ ψ x).det| = |(e' (ψ x)).det| / |(e x).det| by rw [eq_div_iff ha, hd]]
  simp only [Frame.volumeDensity]
  field_simp

theorem isLocalIsometry_comp {e'' : Frame} {U'' : Set RealFourSpace} (h : e.IsLocalIsometry U e' U' ψ O)
    (h' : e'.IsLocalIsometry U' e'' U'' ψ' O') : e.IsLocalIsometry U e'' U'' (ψ' ∘ ψ) fun x => O' (ψ x) ∘L O x where
  source_smoothOn := h.source_smoothOn
  target_smoothOn := h'.target_smoothOn
  contDiffOn := h'.contDiffOn.comp h.contDiffOn h.mapsTo
  mapsTo := h'.mapsTo.comp h.mapsTo
  norm_frameChange_apply := fun x hx v => by
    simp [h'.norm_frameChange_apply _ (h.mapsTo hx), h.norm_frameChange_apply x hx]
  fderiv_comp_frame_eq := fun x hx => by
    rw [fderiv_comp x (h'.source_smoothOn.differentiableAt h'.contDiffOn (h.mapsTo hx)) (h.source_smoothOn.differentiableAt h.contDiffOn hx),
      ContinuousLinearMap.comp_assoc, h.fderiv_comp_frame_eq x hx, ← ContinuousLinearMap.comp_assoc,
      h'.fderiv_comp_frame_eq _ (h.mapsTo hx)]
    simp only [Function.comp_apply, ContinuousLinearMap.comp_assoc]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem pullback_apply (Γ' : Connection W) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) (i : Fin 4) :
    Γ'.pullback ψ O x i = ∑ j, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) j • Γ' (ψ x) j := rfl

theorem contDiffOn_pullback {Γ' : Connection W} (h : e.IsLocalIsometry U e' U' ψ O) (hΓ : ContDiffOn ℝ ∞ Γ' U') :
    ContDiffOn ℝ ∞ (Γ'.pullback ψ O) U := by
  refine contDiffOn_pi.2 fun i => ?_
  show ContDiffOn ℝ ∞
    (fun x => ∑ j, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) j • Γ' (ψ x) j) U
  exact ContDiffOn.sum fun j _ =>
    (contDiffOn_frameChange_coord h j i).smul ((contDiffOn_pi.1 hΓ j).comp h.contDiffOn h.mapsTo)

theorem pullback_isMetricOn {Γ' : Connection W} (h : e.IsLocalIsometry U e' U' ψ O) (hΓ : Γ'.IsMetricOn U') :
    (Γ'.pullback ψ O).IsMetricOn U := by
  refine ⟨contDiffOn_pullback h hΓ.contDiffOn, fun x hx i v w => ?_⟩
  simp only [pullback_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, hΓ.inner_apply_eq_neg _ (h.mapsTo hx)]
  simp [Finset.sum_neg_distrib]
end

end LocalIsometryFrameChange
end MonopoleEquations
