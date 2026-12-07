import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace InvertibleOperatorSmoothness

theorem exists_norm_le {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E} {g : ι → E → A} (h : HasUniformDerivBounds k S 1 g) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, ‖g i x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := h.2
  refine ⟨C, hC, fun i x hx => ?_⟩
  have := hb i x hx 0 (Nat.zero_le k)
  simpa [norm_iteratedFDeriv_zero] using this

theorem injective_of_lower_bound {H : RealFourSpace →L[ℝ] RealFourSpace} {c : ℝ} (hc : 0 < c) (h : ∀ v, c * ‖v‖ ≤ ‖H v‖) :
    Function.Injective H := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := h v
  rw [hv, norm_zero] at h1
  have h2 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.mp h2

theorem isInvertible_of_injective {H : RealFourSpace →L[ℝ] RealFourSpace} (h : Function.Injective H) : H.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (H : RealFourSpace →ₗ[ℝ] RealFourSpace) h).toContinuousLinearEquiv, by
    ext v; simp [LinearEquiv.coe_ofInjectiveEndo]⟩

theorem det_ne_zero_of_isInvertible {H : RealFourSpace →L[ℝ] RealFourSpace} (h : H.IsInvertible) : H.det ≠ 0 := by
  obtain ⟨M, hM⟩ := h
  rw [← hM]
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem det_ne_zero_of_lower_bound {H : RealFourSpace →L[ℝ] RealFourSpace} {c : ℝ} (hc : 0 < c) (h : ∀ v, c * ‖v‖ ≤ ‖H v‖) :
    H.det ≠ 0 := det_ne_zero_of_isInvertible (isInvertible_of_injective (injective_of_lower_bound hc h))

theorem isInvertible_of_det_ne_zero {H : RealFourSpace →L[ℝ] RealFourSpace} (h : H.det ≠ 0) : H.IsInvertible :=
  ⟨H.toContinuousLinearEquivOfDetNeZero h, H.coe_toContinuousLinearEquivOfDetNeZero h⟩

theorem isOpen_setOf_det_ne_zero : IsOpen {H : RealFourSpace →L[ℝ] RealFourSpace | H.det ≠ 0} :=
  isOpen_ne_fun ContinuousLinearMap.continuous_det continuous_const

theorem contDiff_det : ContDiff ℝ ∞ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.det) := by
  have e : ∀ A : RealFourSpace →L[ℝ] RealFourSpace, A.det = ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (EuclideanSpace.single i 1) (σ i) := by
    intro A
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Matrix.det_apply]
    simp [LinearMap.toMatrix_apply, Units.smul_def, zsmul_eq_mul]
  simp_rw [e]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_prod fun i _ => ?_
  have : ContDiff ℝ ∞ (fun A : RealFourSpace →L[ℝ] RealFourSpace => A (EuclideanSpace.single i 1)) :=
    contDiff_id.clm_apply contDiff_const
  exact (contDiff_piLp 2).1 this (σ i)

theorem isSmoothNear_inverse {H : RealFourSpace →L[ℝ] RealFourSpace} (h : H.det ≠ 0) :
    IsSmoothNear (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.inverse) H := by
  filter_upwards [isOpen_setOf_det_ne_zero.mem_nhds h] with y hy
  obtain ⟨M, hM⟩ := isInvertible_of_det_ne_zero hy
  rw [← hM]
  exact contDiffAt_map_inverse M

theorem isSmoothNear_log_abs_det {H : RealFourSpace →L[ℝ] RealFourSpace} (h : H.det ≠ 0) :
    IsSmoothNear (fun A : RealFourSpace →L[ℝ] RealFourSpace => Real.log |A.det|) H := by
  filter_upwards [isOpen_setOf_det_ne_zero.mem_nhds h] with y hy
  simp_rw [Real.log_abs]
  exact (Real.contDiffAt_log.mpr hy).comp y contDiff_det.contDiffAt

theorem isSmoothNear_log_inv_abs_det {H : RealFourSpace →L[ℝ] RealFourSpace} (h : H.det ≠ 0) :
    IsSmoothNear (fun A : RealFourSpace →L[ℝ] RealFourSpace => Real.log (|A.det|⁻¹)) H := by
  filter_upwards [isOpen_setOf_det_ne_zero.mem_nhds h] with y hy
  simp_rw [Real.log_inv, Real.log_abs]
  exact ((Real.contDiffAt_log.mpr hy).comp y contDiff_det.contDiffAt).neg

theorem isSmoothNear_inverseSqrt [Fact InverseSqrtProperties] {H : RealFourSpace →L[ℝ] RealFourSpace} (h : H ∈ positiveDefiniteOperators) : IsSmoothNear inverseSqrt H := by
  have A := (Fact.out : InverseSqrtProperties)
  filter_upwards [A.isOpen_posSymmPart.mem_nhds h] with y hy
  exact A.invSqrt_spec.1.contDiffAt (A.isOpen_posSymmPart.mem_nhds hy)

def boundedBelowOperators (C c : ℝ) : Set (RealFourSpace →L[ℝ] RealFourSpace) := closedBall 0 C ∩ {H | ∀ v, c * ‖v‖ ≤ ‖H v‖}

def coerciveOperators (C c : ℝ) : Set (RealFourSpace →L[ℝ] RealFourSpace) := closedBall 0 C ∩ {H | ∀ v, c * ‖v‖ ^ 2 ≤ ⟪H v, v⟫}

theorem isCompact_boundedBelowOperators (C c : ℝ) : IsCompact (boundedBelowOperators C c) := by
  refine (isCompact_closedBall 0 C).inter_right ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun v =>
    isClosed_le continuous_const (continuous_id.clm_apply continuous_const).norm

theorem isCompact_coerciveOperators (C c : ℝ) : IsCompact (coerciveOperators C c) := by
  refine (isCompact_closedBall 0 C).inter_right ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun v =>
    isClosed_le continuous_const ((continuous_id.clm_apply continuous_const).inner continuous_const)

theorem coerciveOperators_subset_positiveDefiniteOperators {C c : ℝ} (hc : 0 < c) : coerciveOperators C c ⊆ positiveDefiniteOperators := by
  intro H hH v hv
  have h1 := hH.2 v
  have h2 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h3 : 0 < c * ‖v‖ ^ 2 := by positivity
  linarith

theorem hasUniformDerivBounds_comp_of_isCompact [Fact UniformDerivBoundsClosedUnderComp] {ι E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ} {S : ι → Set E} {w : ι → ℝ}
    {K : Set (RealFourSpace →L[ℝ] RealFourSpace)} (F : (RealFourSpace →L[ℝ] RealFourSpace) → B) (hK : IsCompact K) (hF : ∀ y ∈ K, IsSmoothNear F y)
    {g g' : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)} (hg : HasUniformDerivBounds k S 1 g) (hgK : ∀ i, MapsTo (g i) (S i) K) :
    HasUniformDerivBounds k S 1 (fun i x => F (g i x)) ∧ (HasUniformDerivBounds k S 1 g' → (∀ i, MapsTo (g' i) (S i) K) →
      HasUniformDerivBounds k S w (fun i x => g i x - g' i x) → HasUniformDerivBounds k S w fun i x => F (g i x) - F (g' i x)) :=
  ((@Fact.out UniformDerivBoundsClosedUnderComp _) k S w).2.1 K F g g' hK hF hg hgK

end InvertibleOperatorSmoothness

theorem uniformBoundsInvLogDetInvSqrt_of_componentBounds [Fact UniformDerivBoundsClosedUnderComp] [Fact InverseSqrtProperties] : UniformBoundsInvLogDetInvSqrt := by
  intro ι E _ _ k S w c H H' hc hH
  obtain ⟨C1, hC1, hb1⟩ := InvertibleOperatorSmoothness.exists_norm_le hH
  have mapK : ∀ (G : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)) (C : ℝ), (∀ i, ∀ x ∈ S i, ‖G i x‖ ≤ C) →
      (∀ i, ∀ x ∈ S i, ∀ v, c * ‖v‖ ≤ ‖G i x v‖) → ∀ i, MapsTo (G i) (S i) (InvertibleOperatorSmoothness.boundedBelowOperators C c) :=
    fun G C hb hl i x hx => ⟨mem_closedBall_zero_iff.2 (hb i x hx), hl i x hx⟩
  have mapP : ∀ (G : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)) (C : ℝ), (∀ i, ∀ x ∈ S i, ‖G i x‖ ≤ C) →
      (∀ i, ∀ x ∈ S i, G i x ∈ posDefOperators ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪G i x v, v⟫) →
      ∀ i, MapsTo (G i) (S i) (InvertibleOperatorSmoothness.coerciveOperators C c) :=
    fun G C hb hl i x hx => ⟨mem_closedBall_zero_iff.2 (hb i x hx), (hl i x hx).2⟩
  have smI : ∀ C, ∀ y ∈ InvertibleOperatorSmoothness.boundedBelowOperators C c, IsSmoothNear (fun A : RealFourSpace →L[ℝ] RealFourSpace => A.inverse) y :=
    fun C y hy => InvertibleOperatorSmoothness.isSmoothNear_inverse (InvertibleOperatorSmoothness.det_ne_zero_of_lower_bound hc hy.2)
  have smL : ∀ C, ∀ y ∈ InvertibleOperatorSmoothness.boundedBelowOperators C c, IsSmoothNear (fun A : RealFourSpace →L[ℝ] RealFourSpace => Real.log |A.det|) y :=
    fun C y hy => InvertibleOperatorSmoothness.isSmoothNear_log_abs_det (InvertibleOperatorSmoothness.det_ne_zero_of_lower_bound hc hy.2)
  have smQ : ∀ C, ∀ y ∈ InvertibleOperatorSmoothness.coerciveOperators C c, IsSmoothNear inverseSqrt y :=
    fun C y hy => InvertibleOperatorSmoothness.isSmoothNear_inverseSqrt (InvertibleOperatorSmoothness.coerciveOperators_subset_positiveDefiniteOperators hc hy)
  have hmax : ∀ (G : ι → E → (RealFourSpace →L[ℝ] RealFourSpace)), HasUniformDerivBounds k S 1 G → ∃ C, (∀ i, ∀ x ∈ S i, ‖H i x‖ ≤ C) ∧
      ∀ i, ∀ x ∈ S i, ‖G i x‖ ≤ C := by
    intro G hG
    obtain ⟨C2, -, hb2⟩ := InvertibleOperatorSmoothness.exists_norm_le hG
    exact ⟨max C1 C2, fun i x hx => (hb1 i x hx).trans (le_max_left _ _),
      fun i x hx => (hb2 i x hx).trans (le_max_right _ _)⟩
  refine ⟨fun hl => ⟨?_, ?_, fun hH' hl' hd => ?_⟩, fun hp => ?_⟩
  · exact (InvertibleOperatorSmoothness.hasUniformDerivBounds_comp_of_isCompact (w := w) (g' := H) _ (InvertibleOperatorSmoothness.isCompact_boundedBelowOperators C1 c) (smI C1) hH
      (mapK H C1 hb1 hl)).1
  · exact (InvertibleOperatorSmoothness.hasUniformDerivBounds_comp_of_isCompact (w := w) (g' := H) _ (InvertibleOperatorSmoothness.isCompact_boundedBelowOperators C1 c) (smL C1) hH
      (mapK H C1 hb1 hl)).1
  · obtain ⟨C, hbH, hbH'⟩ := hmax H' hH'
    exact ⟨(InvertibleOperatorSmoothness.hasUniformDerivBounds_comp_of_isCompact _ (InvertibleOperatorSmoothness.isCompact_boundedBelowOperators C c) (smI C) hH (mapK H C hbH hl)).2 hH'
        (mapK H' C hbH' hl') hd,
      (InvertibleOperatorSmoothness.hasUniformDerivBounds_comp_of_isCompact _ (InvertibleOperatorSmoothness.isCompact_boundedBelowOperators C c) (smL C) hH (mapK H C hbH hl)).2 hH'
        (mapK H' C hbH' hl') hd⟩
  have hQ : HasUniformDerivBounds k S 1 (fun i x => inverseSqrt (H i x)) :=
    (InvertibleOperatorSmoothness.hasUniformDerivBounds_comp_of_isCompact (w := w) (g' := H) _ (InvertibleOperatorSmoothness.isCompact_coerciveOperators C1 c) (smQ C1) hH
      (mapP H C1 hb1 hp)).1
  refine ⟨hQ, ?_, fun hH' hp' hd => ?_⟩
  · obtain ⟨C3, hC3, hb3⟩ := InvertibleOperatorSmoothness.exists_norm_le hQ
    refine ⟨(C3 * C1 + 1)⁻¹, by positivity, fun i x hx v => ?_⟩
    have hs := ((Fact.out : InverseSqrtProperties).invSqrt_spec.2 (H i x) (hp i x hx).1).2
    have hv : inverseSqrt (H i x) (H i x (inverseSqrt (H i x) v)) = v := by
      simpa using congrArg (fun M => M v) hs
    have h1 : ‖v‖ ≤ C3 * (C1 * ‖inverseSqrt (H i x) v‖) := by
      calc ‖v‖ = ‖inverseSqrt (H i x) (H i x (inverseSqrt (H i x) v))‖ := by rw [hv]
        _ ≤ ‖inverseSqrt (H i x)‖ * ‖H i x (inverseSqrt (H i x) v)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C3 * (C1 * ‖inverseSqrt (H i x) v‖) :=
          mul_le_mul (hb3 i x hx) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hb1 i x hx) (norm_nonneg _))) (norm_nonneg _) hC3
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (inverseSqrt (H i x) v)]
  · obtain ⟨C, hbH, hbH'⟩ := hmax H' hH'
    exact (InvertibleOperatorSmoothness.hasUniformDerivBounds_comp_of_isCompact _ (InvertibleOperatorSmoothness.isCompact_coerciveOperators C c) (smQ C) hH (mapP H C hbH hp)).2 hH'
      (mapP H' C hbH' hp') hd

instance instFactUniformBoundsInvLogDetInvSqrt [Fact UniformDerivBoundsClosedUnderComp] [Fact InverseSqrtProperties] : Fact UniformBoundsInvLogDetInvSqrt := ⟨uniformBoundsInvLogDetInvSqrt_of_componentBounds⟩

end MonopoleEquations
