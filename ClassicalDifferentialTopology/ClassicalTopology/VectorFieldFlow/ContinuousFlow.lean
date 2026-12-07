import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.GlobalFlow

open scoped Manifold Topology ContDiff
open Set Filter Function Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : (x : M) → TangentSpace I x}

private theorem exists_pos_forall_le {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i, 0 < ε i) : ∃ ε₁ > (0 : ℝ), ∀ i ∈ T, ε₁ ≤ ε i := by
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨i, hi, hi'⟩ := T.exists_mem_eq_inf' h ε
    exact ⟨T.inf' h ε, hi' ▸ hε i, fun i hi ↦ T.inf'_le ε hi⟩

section

variable [IsManifold I 1 M] [CompleteSpace E]

theorem exists_continuousOn_isMIntegralCurveOn {x₀ : M}
    (hX : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ ε > (0 : ℝ), ∃ Φ : ℝ → M → M,
      (∀ x ∈ U, Φ 0 x = x ∧ IsMIntegralCurveOn (Φ · x) X (Ioo (-ε) ε)) ∧
      ContinuousOn (fun p : ℝ × M ↦ Φ p.1 p.2) (Ioo (-ε) ε ×ˢ U) := by
  rw [contMDiffAt_iff] at hX
  obtain ⟨_, hX⟩ := hX
  set F : E → E × E := (extChartAt I.tangent (⟨x₀, X x₀⟩ : TangentBundle I M)) ∘
    (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∘ (extChartAt I x₀).symm with hF
  set z₀ : E := extChartAt I x₀ x₀ with hz₀
  have hg : ContDiffAt ℝ 1 (fun y ↦ (F y).2) z₀ :=
    (hX.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  obtain ⟨ε₀, hε₀, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hg
  obtain ⟨α, hα, hcont⟩ :=
    (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  obtain ⟨η, hη, hball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior z₀ ((I.isInteriorPoint_iff).mp hx)
  have hz₀r : z₀ ∈ closedBall z₀ (r : ℝ) := mem_closedBall_self r.2
  have h0 : (0 : ℝ) ∈ Icc (0 - ε₀) (0 + ε₀) := by constructor <;> linarith
  have hc := hcont ⟨z₀, 0⟩ (mk_mem_prod hz₀r h0)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hc⟩ := hc η hη
  rw [(hα z₀ hz₀r).1] at hc
  set ε : ℝ := min δ ε₀ with hε
  set U : Set M := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball z₀ (min δ r) with hU
  set Φ : ℝ → M → M := fun t x ↦ (extChartAt I x₀).symm (α ⟨extChartAt I x₀ x, t⟩) with hΦ
  have key : ∀ x ∈ U, ∀ t ∈ Ioo (-ε) ε, extChartAt I x₀ x ∈ closedBall z₀ (r : ℝ) ∧
      Icc (0 - ε₀) (0 + ε₀) ∈ 𝓝 t ∧
      α ⟨extChartAt I x₀ x, t⟩ ∈ interior (extChartAt I x₀).target := by
    rintro x ⟨-, hxb⟩ t ht
    rw [mem_preimage, mem_ball, lt_min_iff] at hxb
    rw [hε, mem_Ioo, neg_lt, lt_min_iff, lt_min_iff] at ht
    have hzr : extChartAt I x₀ x ∈ closedBall z₀ (r : ℝ) := mem_closedBall.mpr hxb.2.le
    have htIcc : Icc (0 - ε₀) (0 + ε₀) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    refine ⟨hzr, htIcc, hball ?_⟩
    rw [mem_ball]
    apply hc (mk_mem_prod hzr (mem_of_mem_nhds htIcc))
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨mem_ball.mp hxb.1, ?_⟩
    change dist t 0 < δ
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1.1], ht.2.1⟩
  refine ⟨U, isOpen_extChartAt_preimage' x₀ isOpen_ball, ⟨mem_extChartAt_source x₀, ?_⟩,
    ε, lt_min hδ hε₀, Φ, fun x hxU ↦ ⟨?_, fun t ht ↦ ?_⟩, ?_⟩
  · exact mem_ball_self (lt_min hδ hr)
  · have hε' : (0 : ℝ) < ε := lt_min hδ hε₀
    obtain ⟨hzr, -, -⟩ := key x hxU 0 ⟨neg_lt_zero.mpr hε', hε'⟩
    simp only [hΦ]
    rw [(hα _ hzr).1, (extChartAt I x₀).left_inv hxU.1]
  · obtain ⟨hzr, htIcc, hmem⟩ := key x hxU t ht
    exact (hasMFDerivAt_extChartAt_symm_comp (X := X) (f := fun t ↦ α ⟨extChartAt I x₀ x, t⟩)
      (((hα _ hzr).2 t (mem_of_mem_nhds htIcc)).hasDerivAt htIcc) hmem).hasMFDerivWithinAt
  · have h1 : ContinuousOn (fun p : ℝ × M ↦ (⟨extChartAt I x₀ p.2, p.1⟩ : E × ℝ))
        (Ioo (-ε) ε ×ˢ U) :=
      ((continuousOn_extChartAt x₀).comp continuous_snd.continuousOn
        fun p hp ↦ hp.2.1).prodMk continuous_fst.continuousOn
    change ContinuousOn
      ((extChartAt I x₀).symm ∘ α ∘ fun p : ℝ × M ↦ (⟨extChartAt I x₀ p.2, p.1⟩ : E × ℝ)) _
    refine (continuousOn_extChartAt_symm x₀).comp (hcont.comp h1 fun p hp ↦ ?_) fun p hp ↦ ?_
    · exact ⟨(key p.2 hp.2 p.1 hp.1).1, mem_of_mem_nhds (key p.2 hp.2 p.1 hp.1).2.1⟩
    · exact interior_subset (key p.2 hp.2 p.1 hp.1).2.2

end

section

variable {hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X}

theorem flow_zero_eq_id : flow hc 0 = id := funext flow_zero

variable [IsManifold I 1 M] [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]

omit [CompleteSpace E] in
theorem flow_eq_self_of_eq_zero
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) {x : M}
    (h0 : X x = 0) (t : ℝ) : flow hc t x = x :=
  (eq_flow_of_isMIntegralCurve hX (isMIntegralCurve_const h0) t).symm

theorem exists_isOpen_continuousOn_flow
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ ε > (0 : ℝ),
      ContinuousOn (fun p : ℝ × M ↦ flow hc p.1 p.2) (Ioo (-ε) ε ×ˢ U) := by
  obtain ⟨U, hU, hx₀, ε, hε, Φ, hΦ, hcont⟩ :=
    exists_continuousOn_isMIntegralCurveOn (hX x₀) BoundarylessManifold.isInteriorPoint
  refine ⟨U, hU, hx₀, ε, hε, hcont.congr fun p hp ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hX
    ((isMIntegralCurve_flow p.2).isMIntegralCurveOn _) (hΦ p.2 hp.2).2
    (by rw [flow_zero, (hΦ p.2 hp.2).1]) hp.1

theorem continuousAt_flow_uncurry_zero
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (x₀ : M) :
    ContinuousAt (fun p : ℝ × M ↦ flow hc p.1 p.2) (0, x₀) := by
  obtain ⟨U, hU, hx₀, ε, hε, hcont⟩ := exists_isOpen_continuousOn_flow (hc := hc) hX x₀
  exact hcont.continuousAt
    (prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) (hU.mem_nhds hx₀))

theorem continuousAt_flow
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (t : ℝ) (x₀ : M) :
    ContinuousAt (flow hc t) x₀ := by
  choose U hU hxU ε hε hcont using fun y : M ↦ exists_isOpen_continuousOn_flow (hc := hc) hX y
  have hSc : IsCompact ((fun s ↦ flow hc s x₀) '' uIcc 0 t) :=
    isCompact_uIcc.image (continuous_flow x₀)
  obtain ⟨T, -, hcover⟩ := hSc.elim_nhds_subcover U fun y _ ↦ (hU y).mem_nhds (hxU y)
  obtain ⟨ε₁, hε₁, hle⟩ := exists_pos_forall_le T ε hε
  have hstep : ∀ s ∈ uIcc 0 t, ∀ τ ∈ Ioo (-ε₁) ε₁,
      ContinuousAt (flow hc τ) (flow hc s x₀) := by
    intro s hs τ hτ
    obtain ⟨y, hy, hsy⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem _ hs))
    have hτ' : τ ∈ Ioo (-ε y) (ε y) := Ioo_subset_Ioo (neg_le_neg (hle y hy)) (hle y hy) hτ
    exact ((hcont y).continuousAt
      (prod_mem_nhds (isOpen_Ioo.mem_nhds hτ') ((hU y).mem_nhds hsy))).comp
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε₁)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hτ : t / n ∈ Ioo (-ε₁) ε₁ := by
    rw [mem_Ioo, ← abs_lt, abs_div, Nat.abs_cast, div_lt_iff₀ hn0, mul_comm, ← div_lt_iff₀ hε₁]
    exact hn
  have key : ∀ m : ℕ, m ≤ n → ContinuousAt (flow hc (m * (t / n))) x₀ := by
    intro m
    induction m with
    | zero =>
      intro
      rw [Nat.cast_zero, zero_mul, flow_zero_eq_id]
      exact continuousAt_id
    | succ m ih =>
      intro hm
      have hm' : (m : ℝ) * (t / n) ∈ uIcc 0 t := by
        have h1 : (0 : ℝ) ≤ m / n := by positivity
        have h2 : (m : ℝ) / n ≤ 1 := by
          rw [div_le_one hn0]; exact_mod_cast Nat.le_of_succ_le hm
        rw [show (m : ℝ) * (t / n) = (m / n) * t by ring]
        rcases le_total 0 t with ht | ht
        · exact mem_uIcc.mpr (Or.inl ⟨by nlinarith, by nlinarith⟩)
        · exact mem_uIcc.mpr (Or.inr ⟨by nlinarith, by nlinarith⟩)
      have hcomp : flow hc ((m + 1 : ℕ) * (t / n)) = flow hc (t / n) ∘ flow hc (m * (t / n)) := by
        ext x
        rw [comp_apply, ← flow_add hX]
        congr 1
        push_cast
        ring
      rw [hcomp]
      exact (hstep _ hm' _ hτ).comp (ih (Nat.le_of_succ_le hm))
  have := key n le_rfl
  rwa [mul_div_cancel₀ _ hn0.ne'] at this

theorem continuous_flow_of_contMDiff
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (t : ℝ) :
    Continuous (flow hc t) :=
  continuous_iff_continuousAt.mpr (continuousAt_flow hX t)

theorem continuous_flow_uncurry
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    Continuous (fun p : ℝ × M ↦ flow hc p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨t₀, x₀⟩ ↦ ?_
  have h0 := continuousAt_flow_uncurry_zero (hc := hc) hX (flow hc t₀ x₀)
  have hg : ContinuousAt (fun p : ℝ × M ↦ ((p.1 - t₀, flow hc t₀ p.2) : ℝ × M)) (t₀, x₀) :=
    (continuousAt_fst.sub continuousAt_const).prodMk
      ((continuousAt_flow hX t₀ _).comp continuousAt_snd)
  refine (ContinuousAt.comp_of_eq h0 hg (by simp)).congr (Eventually.of_forall fun p ↦ ?_)
  change flow hc (p.1 - t₀) (flow hc t₀ p.2) = flow hc p.1 p.2
  rw [← flow_add hX, sub_add_cancel]

def flowHomeomorph (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (t : ℝ) :
    M ≃ₜ M where
  toEquiv := flowEquiv hc hX t
  continuous_toFun := continuous_flow_of_contMDiff hX t
  continuous_invFun := continuous_flow_of_contMDiff hX (-t)

@[simp]
theorem flowHomeomorph_apply
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    flowHomeomorph hc hX t x = flow hc t x := rfl

@[simp]
theorem flowHomeomorph_symm_apply
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    (flowHomeomorph hc hX t).symm x = flow hc (-t) x := rfl

theorem coe_flowHomeomorph
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (t : ℝ) :
    ⇑(flowHomeomorph hc hX t) = flow hc t := rfl

theorem flowHomeomorph_toEquiv
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (t : ℝ) :
    (flowHomeomorph hc hX t).toEquiv = flowEquiv hc hX t := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow
