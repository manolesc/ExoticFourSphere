import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Filter Function Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : (x : M) → TangentSpace I x}

section

variable [IsManifold I 1 M]

theorem hasMFDerivAt_extChartAt_symm_comp {x₀ : M} {f : ℝ → E} {t : ℝ}
    (hf : HasDerivAt f
      ((extChartAt I.tangent (⟨x₀, X x₀⟩ : TangentBundle I M))
        ⟨(extChartAt I x₀).symm (f t), X ((extChartAt I x₀).symm (f t))⟩).2 t)
    (hmem : f t ∈ interior (extChartAt I x₀).target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I x₀).symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (((extChartAt I x₀).symm ∘ f) t))) := by
  set y := (extChartAt I x₀).symm (f t)
  have hf' : HasDerivAt f (tangentCoordChange I y x₀ y (X y)) t := by
    rw [tangentCoordChange_def]
    exact hf
  have ht : f t ∈ (extChartAt I x₀).target := interior_subset hmem
  have hy0 : y ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target ht
  have hyy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hfy : extChartAt I x₀ y = f t := (extChartAt I x₀).right_inv ht
  have hnhds : range I ∈ 𝓝 (f t) :=
    mem_nhds_iff.2 ⟨interior (extChartAt I x₀).target,
      interior_subset.trans (extChartAt_target_subset_range x₀), isOpen_interior, hmem⟩
  have hout : HasFDerivAt (extChartAt I y ∘ (extChartAt I x₀).symm)
      (tangentCoordChange I x₀ y y) (f t) := by
    have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x₀) (y := y) (z := y) ⟨hy0, hyy⟩
    rw [hfy] at h
    exact h.hasFDerivAt hnhds
  have hv : tangentCoordChange I x₀ y y (tangentCoordChange I y x₀ y (X y)) = X y := by
    rw [tangentCoordChange_comp ⟨⟨hyy, hy0⟩, hyy⟩, tangentCoordChange_self hyy]
  have key : HasDerivAt (extChartAt I y ∘ (extChartAt I x₀).symm ∘ f) (X y) t := by
    have h := hout.comp_hasDerivAt t hf'
    rw [hv] at h
    exact h
  refine ⟨(continuousAt_extChartAt_symm'' ht).comp hf'.continuousAt, ?_⟩
  exact key.hasFDerivAt.hasFDerivWithinAt

theorem exists_mem_nhds_isMIntegralCurveOn [CompleteSpace E] {x₀ : M}
    (hX : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) :
    ∃ U ∈ 𝓝 x₀, ∃ ε > (0 : ℝ), ∀ x ∈ U,
      ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ X (Ioo (-ε) ε) := by
  obtain ⟨-, hcd⟩ := contMDiffAt_iff.1 hX
  have hg := (hcd.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  obtain ⟨ε₀, hε₀, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hg
  obtain ⟨α, hα, hαc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  obtain ⟨η, hη, hball⟩ :=
    Metric.isOpen_iff.1 isOpen_interior _ (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have hz₀ : extChartAt I x₀ x₀ ∈ closedBall (extChartAt I x₀ x₀) r := mem_closedBall_self hr.le
  have h0 : (0 : ℝ) ∈ Icc (0 - ε₀) (0 + ε₀) := ⟨by linarith, by linarith⟩
  have hα₀ : α (extChartAt I x₀ x₀, 0) = extChartAt I x₀ x₀ := (hα _ hz₀).1
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1
    (hαc _ (mk_mem_prod hz₀ h0)) η hη
  refine ⟨(extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) (min δ r),
    inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (ball_mem_nhds _ (lt_min hδ hr))),
    min δ ε₀, lt_min hδ hε₀, ?_⟩
  rintro x ⟨hxs, hxb⟩
  have hxb' : dist (extChartAt I x₀ x) (extChartAt I x₀ x₀) < min δ r := hxb
  have hz : extChartAt I x₀ x ∈ closedBall (extChartAt I x₀ x₀) r :=
    mem_closedBall.2 (le_of_lt (lt_of_lt_of_le hxb' (min_le_right _ _)))
  obtain ⟨hαz, hαd⟩ := hα _ hz
  refine ⟨(extChartAt I x₀).symm ∘ fun s ↦ α (extChartAt I x₀ x, s), ?_, ?_⟩
  · change (extChartAt I x₀).symm (α (extChartAt I x₀ x, 0)) = x
    rw [hαz]
    exact (extChartAt I x₀).left_inv hxs
  intro s hs
  obtain ⟨hs1, hs2⟩ := hs
  have hsδ : |s| < δ := abs_lt.2 ⟨by linarith [min_le_left δ ε₀], by linarith [min_le_left δ ε₀]⟩
  have hsI : s ∈ Icc (0 - ε₀) (0 + ε₀) :=
    ⟨by linarith [min_le_right δ ε₀], by linarith [min_le_right δ ε₀]⟩
  have hd := (hαd s hsI).hasDerivAt
    (Icc_mem_nhds (by linarith [min_le_right δ ε₀]) (by linarith [min_le_right δ ε₀]))
  have hdist : dist (extChartAt I x₀ x, s) (extChartAt I x₀ x₀, (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (lt_of_lt_of_le hxb' (min_le_left _ _)) hsδ
  have hin : α (extChartAt I x₀ x, s) ∈ interior (extChartAt I x₀).target := by
    apply hball
    rw [mem_ball, ← hα₀]
    exact hcont (mk_mem_prod hz hsI) hdist
  exact (hasMFDerivAt_extChartAt_symm_comp hd hin).hasMFDerivWithinAt

end

section

variable [IsManifold I 1 M] [CompleteSpace E] [BoundarylessManifold I M]

theorem exists_forall_isMIntegralCurveOn_of_isCompact_support
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ x ∉ K, X x = 0) :
    ∃ ε > (0 : ℝ), ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ X (Ioo (-ε) ε) := by
  choose U hU ε hε hγ using fun x₀ : M ↦
    exists_mem_nhds_isMIntegralCurveOn (hX x₀) BoundarylessManifold.isInteriorPoint
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover U fun x _ ↦ hU x
  obtain ⟨ε', hε', hle⟩ : ∃ ε' > (0 : ℝ), ∀ y ∈ t, ε' ≤ ε y := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨y, hy, hy'⟩ := t.exists_mem_eq_inf' h ε
      exact ⟨t.inf' h ε, hy' ▸ hε y, fun y hy ↦ t.inf'_le ε hy⟩
  refine ⟨ε', hε', fun x ↦ ?_⟩
  by_cases hxK : x ∈ K
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hxK)
    obtain ⟨γ, hγ0, hγ⟩ := hγ y x hxy
    exact ⟨γ, hγ0, hγ.mono (Ioo_subset_Ioo (neg_le_neg (hle y hy)) (hle y hy))⟩
  · exact ⟨fun _ ↦ x, rfl, (isMIntegralCurve_const (hsupp x hxK)).isMIntegralCurveOn _⟩

theorem exists_isMIntegralCurve_of_isCompact_support [T2Space M]
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ x ∉ K, X x = 0) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X := by
  obtain ⟨ε, hε, h⟩ := exists_forall_isMIntegralCurveOn_of_isCompact_support hX hK hsupp
  exact exists_isMIntegralCurve_of_isMIntegralCurveOn hX hε h x

theorem exists_isMIntegralCurve_of_compactSpace [T2Space M] [CompactSpace M]
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X :=
  exists_isMIntegralCurve_of_isCompact_support hX isCompact_univ
    (fun x hx ↦ absurd (mem_univ x) hx) x

end

section

theorem _root_.IsMIntegralCurve.hasDerivAt_comp {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    {f : M → ℝ} (t : ℝ) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) :
    HasDerivAt (f ∘ γ) (mfderiv I 𝓘(ℝ, ℝ) f (γ t) (X (γ t))) t := by
  have h := (hf.hasMFDerivAt.comp t (hγ t)).hasFDerivAt.hasDerivAt
  refine h.congr_deriv ?_
  change mfderiv I 𝓘(ℝ, ℝ) f (γ t) (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • X (γ t)) = _
  rw [one_apply_eq_self, one_smul]

end

section

def flow (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X) (t : ℝ) (x : M) : M :=
  Classical.choose (hc x) t

variable {hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X}

@[simp]
theorem flow_zero (x : M) : flow hc 0 x = x := (Classical.choose_spec (hc x)).1

theorem isMIntegralCurve_flow (x : M) : IsMIntegralCurve (fun t ↦ flow hc t x) X :=
  (Classical.choose_spec (hc x)).2

theorem continuous_flow (x : M) : Continuous (fun t ↦ flow hc t x) :=
  (isMIntegralCurve_flow x).continuous

variable [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]

theorem eq_flow_of_isMIntegralCurve
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (t : ℝ) : γ t = flow hc t (γ 0) :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hX hγ
    (isMIntegralCurve_flow (γ 0)) (flow_zero (γ 0)).symm) t

theorem flow_add (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (s t : ℝ) (x : M) : flow hc (s + t) x = flow hc s (flow hc t x) := by
  have h := eq_flow_of_isMIntegralCurve (hc := hc) hX
    ((isMIntegralCurve_flow (hc := hc) x).comp_add t) s
  simpa using h

theorem flow_neg_flow (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (t : ℝ) (x : M) : flow hc (-t) (flow hc t x) = x := by
  rw [← flow_add hX, neg_add_cancel, flow_zero]

theorem flow_flow_neg (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (t : ℝ) (x : M) : flow hc t (flow hc (-t) x) = x := by
  rw [← flow_add hX, add_neg_cancel, flow_zero]

def flowEquiv (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (t : ℝ) :
    M ≃ M where
  toFun := flow hc t
  invFun := flow hc (-t)
  left_inv := flow_neg_flow hX t
  right_inv := flow_flow_neg hX t

@[simp]
theorem flowEquiv_apply (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (t : ℝ) (x : M) : flowEquiv hc hX t x = flow hc t x := rfl

@[simp]
theorem flowEquiv_symm_apply
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (t : ℝ) (x : M) : (flowEquiv hc hX t).symm x = flow hc (-t) x := rfl

end

section

variable {hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X} {f : M → ℝ} {ρ : M → ℝ}

theorem hasDerivAt_flow (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (x : M) (t : ℝ) :
    HasDerivAt (fun t ↦ f (flow hc t x))
      (mfderiv I 𝓘(ℝ, ℝ) f (flow hc t x) (X (flow hc t x))) t :=
  (isMIntegralCurve_flow x).hasDerivAt_comp t (hf _)

theorem hasDerivAt_flow_of_mfderiv_eq (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hρ : ∀ y : M, mfderiv I 𝓘(ℝ, ℝ) f y (X y) = ρ y) (x : M) (t : ℝ) :
    HasDerivAt (fun t ↦ f (flow hc t x)) (ρ (flow hc t x)) t :=
  (hasDerivAt_flow hf x t).congr_deriv (hρ _)

theorem deriv_flow (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hρ : ∀ y : M, mfderiv I 𝓘(ℝ, ℝ) f y (X y) = ρ y) (x : M) (t : ℝ) :
    deriv (fun t ↦ f (flow hc t x)) t = ρ (flow hc t x) :=
  (hasDerivAt_flow_of_mfderiv_eq hf hρ x t).deriv

theorem differentiable_flow (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (x : M) :
    Differentiable ℝ (fun t ↦ f (flow hc t x)) :=
  fun t ↦ (hasDerivAt_flow hf x t).differentiableAt

theorem monotone_flow_of_nonneg (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hρ : ∀ y : M, mfderiv I 𝓘(ℝ, ℝ) f y (X y) = ρ y) (h0 : ∀ y, 0 ≤ ρ y) (x : M) :
    Monotone (fun t ↦ f (flow hc t x)) :=
  monotone_of_deriv_nonneg (differentiable_flow hf x) fun t ↦ by
    rw [deriv_flow hf hρ]; exact h0 _

theorem hasDerivAt_flow_sub_mul (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hρ : ∀ y : M, mfderiv I 𝓘(ℝ, ℝ) f y (X y) = ρ y) (c : ℝ) (x : M) (t : ℝ) :
    HasDerivAt (fun t ↦ f (flow hc t x) - c * t) (ρ (flow hc t x) - c) t := by
  simpa using (hasDerivAt_flow_of_mfderiv_eq hf hρ x t).fun_sub ((hasDerivAt_id t).const_mul c)

theorem antitone_flow_sub_mul (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hρ : ∀ y : M, mfderiv I 𝓘(ℝ, ℝ) f y (X y) = ρ y) {c : ℝ} (hle : ∀ y, ρ y ≤ c) (x : M) :
    Antitone (fun t ↦ f (flow hc t x) - c * t) :=
  antitone_of_deriv_nonpos (fun t ↦ (hasDerivAt_flow_sub_mul hf hρ c x t).differentiableAt)
    fun t ↦ by rw [(hasDerivAt_flow_sub_mul hf hρ c x t).deriv, sub_nonpos]; exact hle _

theorem flow_le_add_mul (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hρ : ∀ y : M, mfderiv I 𝓘(ℝ, ℝ) f y (X y) = ρ y) {c : ℝ} (hle : ∀ y, ρ y ≤ c) (x : M)
    {t : ℝ} (ht : 0 ≤ t) : f (flow hc t x) ≤ f x + c * t := by
  have := antitone_flow_sub_mul (hc := hc) hf hρ hle x ht
  simp only [flow_zero, mul_zero, sub_zero] at this
  linarith

theorem flow_eq_add_of_eq_one_on (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hρ : ∀ y : M, mfderiv I 𝓘(ℝ, ℝ) f y (X y) = ρ y) (x : M) {t : ℝ}
    (h1 : ∀ s ∈ uIcc 0 t, ρ (flow hc s x) = 1) : f (flow hc t x) = f x + t := by
  have hd : ∀ s, HasDerivAt (fun s ↦ f (flow hc s x) - 1 * s) (ρ (flow hc s x) - 1) s :=
    hasDerivAt_flow_sub_mul hf hρ 1 x
  have hcont : ContinuousOn (fun s ↦ f (flow hc s x) - 1 * s) (uIcc 0 t) :=
    fun s _ ↦ (hd s).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s ↦ f (flow hc s x) - 1 * s) (interior (uIcc 0 t)) :=
    fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt
  have hd0 : ∀ s ∈ interior (uIcc 0 t), deriv (fun s ↦ f (flow hc s x) - 1 * s) s = 0 :=
    fun s hs ↦ by rw [(hd s).deriv, h1 s (interior_subset hs), sub_self]
  have hmono := monotoneOn_of_deriv_nonneg (convex_uIcc 0 t) hcont hdiff
    fun s hs ↦ (hd0 s hs).symm.le
  have hanti := antitoneOn_of_deriv_nonpos (convex_uIcc 0 t) hcont hdiff
    fun s hs ↦ (hd0 s hs).le
  have h0t : f (flow hc t x) - 1 * t = f (flow hc 0 x) - 1 * 0 := by
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (hanti left_mem_uIcc right_mem_uIcc ht)
        (hmono left_mem_uIcc right_mem_uIcc ht)
    · exact le_antisymm (hmono right_mem_uIcc left_mem_uIcc ht)
        (hanti right_mem_uIcc left_mem_uIcc ht)
  simp only [flow_zero, mul_zero, sub_zero, one_mul] at h0t
  linarith

end

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow
