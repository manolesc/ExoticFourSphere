import MonopoleEquations.ControlledCharts.GluedMetricOperatorLinearAlgebra
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedMetricOperatorSmoothness
open MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_zero : realFourSpaceToComplexPair (0 : RealFourSpace) = 0 := by
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [realFourSpaceToComplexPair]

def adjointCLM : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B => by simp
      map_smul' := fun r A => by simp } 1 (fun A => by simp)

theorem adjointCLM_apply (A : RealFourSpace →L[ℝ] RealFourSpace) : adjointCLM A = ContinuousLinearMap.adjoint A := rfl

theorem contDiffAt_fderiv_of_contDiffAt {φ : RealFourSpace → RealFourSpace} {a : RealFourSpace} (h : ContDiffAt ℝ ∞ φ a) :
    ContDiffAt ℝ ∞ (fderiv ℝ φ) a :=
  h.fderiv_right (m := ∞) (by simp)

theorem contDiffAt_fderiv_inverse_of_isInvertible {φ : RealFourSpace → RealFourSpace} {a : RealFourSpace} (h : ContDiffAt ℝ ∞ φ a) (hi : (fderiv ℝ φ a).IsInvertible) :
    ContDiffAt ℝ ∞ (fun y => (fderiv ℝ φ y).inverse) a := by
  obtain ⟨e, he⟩ := hi
  have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at h1
  exact h1.comp a (contDiffAt_fderiv_of_contDiffAt h)

theorem contDiffAt_of_contDiffAt_fderiv_conj {φ : RealFourSpace → RealFourSpace} {a : RealFourSpace} {T : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (h : ContDiffAt ℝ ∞ φ a)
    (hi : ∀ᶠ y in 𝓝 a, (fderiv ℝ φ y).IsInvertible)
    (hT : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ φ y).inverse ∘L T (φ y) ∘L fderiv ℝ φ y) a) :
    ContDiffAt ℝ ∞ T (φ a) := by
  apply contDiffAt_of_contDiffAt_comp h hi.self_of_nhds
  have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ φ y ∘L ((fderiv ℝ φ y).inverse ∘L T (φ y) ∘L fderiv ℝ φ y)
      ∘L (fderiv ℝ φ y).inverse) a :=
    (contDiffAt_fderiv_of_contDiffAt h).clm_comp (hT.clm_comp (contDiffAt_fderiv_inverse_of_isInvertible h hi.self_of_nhds))
  apply h2.congr_of_eventuallyEq
  filter_upwards [hi] with y hy
  ext1 v
  simp [hy.self_apply_inverse]

theorem contDiffAt_of_contDiffAt_adjointConj_fderiv {φ : RealFourSpace → RealFourSpace} {a : RealFourSpace} {H : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (h : ContDiffAt ℝ ∞ φ a)
    (hi : ∀ᶠ y in 𝓝 a, (fderiv ℝ φ y).IsInvertible)
    (hH : ContDiffAt ℝ ∞ (fun y => adjointConj (fderiv ℝ φ y) (H (φ y))) a) :
    ContDiffAt ℝ ∞ H (φ a) := by
  apply contDiffAt_of_contDiffAt_comp h hi.self_of_nhds
  have hM := contDiffAt_fderiv_inverse_of_isInvertible h hi.self_of_nhds
  have h2 : ContDiffAt ℝ ∞ (fun y => adjointCLM (fderiv ℝ φ y).inverse ∘L adjointConj (fderiv ℝ φ y) (H (φ y))
      ∘L (fderiv ℝ φ y).inverse) a :=
    (adjointCLM.contDiff.contDiffAt.comp a hM).clm_comp (hH.clm_comp hM)
  apply h2.congr_of_eventuallyEq
  filter_upwards [hi] with y hy
  have e1 : ContinuousLinearMap.adjoint (fderiv ℝ φ y).inverse ∘L ContinuousLinearMap.adjoint (fderiv ℝ φ y)
      = ContinuousLinearMap.id ℝ RealFourSpace := by
    rw [← ContinuousLinearMap.adjoint_comp, hy.self_comp_inverse]
    exact ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun x y => rfl)).symm
  have e2 : fderiv ℝ φ y ∘L (fderiv ℝ φ y).inverse = ContinuousLinearMap.id ℝ RealFourSpace := hy.self_comp_inverse
  simp only [Function.comp_apply, adjointCLM_apply, adjointConj]
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, hy.self_apply_inverse]
  have := congrArg (fun S : RealFourSpace →L[ℝ] RealFourSpace => S (H (φ y) v)) e1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
  exact this.symm

theorem isInvertible_of_norm_sub_one_lt_one {θ : RealFourSpace →L[ℝ] RealFourSpace} (h : ‖θ - 1‖ < 1) : θ.IsInvertible := by
  have h' : ‖(1 : RealFourSpace →L[ℝ] RealFourSpace) - θ‖ < 1 := by rwa [norm_sub_rev]
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ RealFourSpace (Units.oneSub (1 - θ) h'), ?_⟩
  ext1 v
  simp [Units.val_oneSub]

theorem isInvertible_and_det_eq_of_eq_conj {A T θ : RealFourSpace →L[ℝ] RealFourSpace} (hA : A.IsInvertible) (hθ : θ = A.inverse ∘L T ∘L A)
    (hθi : θ.IsInvertible) : T.IsInvertible ∧ θ.det = T.det := by
  obtain ⟨e, rfl⟩ := hA
  rw [ContinuousLinearMap.inverse_equiv] at hθ
  have hT : T = (e : RealFourSpace →L[ℝ] RealFourSpace) ∘L θ ∘L (e.symm : RealFourSpace →L[ℝ] RealFourSpace) := by
    rw [hθ]; ext1 v; simp
  refine ⟨?_, ?_⟩
  · rw [hT]
    exact (ContinuousLinearMap.isInvertible_equiv).comp (hθi.comp ContinuousLinearMap.isInvertible_equiv)
  · rw [hθ, det_comp, det_comp]
    have : (e.symm : RealFourSpace →L[ℝ] RealFourSpace).det * (e : RealFourSpace →L[ℝ] RealFourSpace).det = 1 := by
      rw [← det_comp]
      have : (e.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L (e : RealFourSpace →L[ℝ] RealFourSpace) = 1 := by ext1 v; simp
      rw [this]; exact LinearMap.det_id
    linear_combination T.det * this

theorem det_adjointConj (A H : RealFourSpace →L[ℝ] RealFourSpace) : (adjointConj A H).det = A.det ^ 2 * H.det := by
  simp only [adjointConj, det_comp, det_adjoint]; ring

theorem inner_self_pos_of_adjointConj_near_coercive {A H H' Lv : RealFourSpace →L[ℝ] RealFourSpace} {C ε : ℝ} (hA : A.IsInvertible) (hH' : H' = adjointConj A H)
    (hL : ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪Lv v, v⟫) (hε : ‖H' - Lv‖ ≤ ε) (hεC : ε < C⁻¹) :
    ∀ w, w ≠ 0 → 0 < ⟪H w, w⟫ := by
  intro w hw
  obtain ⟨e, rfl⟩ := hA
  set v := e.symm w with hv
  have hwv : w = e v := by simp [hv]
  have hv0 : v ≠ 0 := by
    intro h0; apply hw; rw [hwv, h0, map_zero]
  have h1 : ⟪H w, w⟫ = ⟪H' v, v⟫ := by
    rw [hH', hwv]; simp [adjointConj, ContinuousLinearMap.adjoint_inner_left]
  have h2 : |⟪(H' - Lv) v, v⟫| ≤ ε * ‖v‖ ^ 2 := by
    calc |⟪(H' - Lv) v, v⟫| ≤ ‖(H' - Lv) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖H' - Lv‖ * ‖v‖ * ‖v‖ := by gcongr; exact (H' - Lv).le_opNorm v
      _ ≤ ε * ‖v‖ * ‖v‖ := by gcongr
      _ = ε * ‖v‖ ^ 2 := by ring
  have h3 : ⟪H' v, v⟫ = ⟪Lv v, v⟫ + ⟪(H' - Lv) v, v⟫ := by
    simp [inner_sub_left]
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  rw [h1, h3]
  have := hL v
  have h4 := (abs_le.mp h2).1
  nlinarith

theorem sqrt_div_sq_mul_abs_le_exp_bound {a d t v C : ℝ} (ha : 0 < a) (hd : d ≤ 24 * (C + 1) ^ 4) (ht : |t| ≤ 384)
    (hv : -C ≤ v) (hC : 0 ≤ C) :
    √(d / a ^ 2) * |t| ≤ 2000 * (C + 1) ^ 2 * Real.exp C * Real.exp (v - Real.log a) := by
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha.le, Real.exp_sub, Real.exp_log ha]
  have h1 : √d ≤ 5 * (C + 1) ^ 2 := by
    rw [Real.sqrt_le_iff]; constructor
    · positivity
    · nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ C + 1) 4]
  have h2 : 1 ≤ Real.exp C * Real.exp v := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have hs : 0 ≤ √d := Real.sqrt_nonneg _
  have hC1 : 0 ≤ (C + 1) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right _ ha.le
  calc √d * |t| ≤ 5 * (C + 1) ^ 2 * 384 := by
        apply mul_le_mul h1 ht (abs_nonneg _) (by positivity)
    _ ≤ 2000 * (C + 1) ^ 2 * 1 := by nlinarith
    _ ≤ 2000 * (C + 1) ^ 2 * (Real.exp C * Real.exp v) := by gcongr
    _ = 2000 * (C + 1) ^ 2 * Real.exp C * Real.exp v := by ring
end MonopoleEquations.GluedMetricOperatorSmoothness
