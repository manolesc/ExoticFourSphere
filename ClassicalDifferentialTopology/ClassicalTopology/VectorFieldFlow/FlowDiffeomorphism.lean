import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.ContinuousFlow
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.SmoothDependenceOnInitialData
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Diffeomorph

open scoped Manifold Topology ContDiff
open Set Filter Function Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_contDiff_eqOn_ball {g : E → F} {U : Set E} {z₀ : E} {n : ℕ∞}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hg : ContDiffOn ℝ n g U) :
    ∃ G : E → F, ContDiff ℝ n G ∧ ∃ r > (0 : ℝ), ball z₀ r ⊆ U ∧ EqOn G g (ball z₀ r) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  let b : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ b y • g y, ?_, ε / 4, by positivity,
    (ball_subset_ball (by linarith)).trans hball, fun y hy ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact b.contDiff.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hy))
    · have hys : y ∉ tsupport b := by
        rw [b.tsupport_eq]
        intro h
        exact hy (hball (closedBall_subset_ball (by change ε / 2 < ε; linarith) h))
      rw [notMem_tsupport_iff_eventuallyEq] at hys
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hys] with w hw
      simp [hw]
  · change b y • g y = g y
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {X : (x : M) → TangentSpace I x} {n : ℕ∞}
  {hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem contDiffOn_vectorField_extChartAt
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (x₀ : M) :
    ContDiffOn ℝ n (fun y ↦ ((extChartAt I.tangent (⟨x₀, X x₀⟩ : TangentBundle I M))
      ⟨(extChartAt I x₀).symm y, X ((extChartAt I x₀).symm y)⟩).2) (extChartAt I x₀).target := by
  have h := (contMDiff_iff.mp hX).2 x₀ (⟨x₀, X x₀⟩ : TangentBundle I M)
  refine h.snd.mono fun y hy ↦ ⟨hy, ?_⟩
  change (⟨(extChartAt I x₀).symm y, X ((extChartAt I x₀).symm y)⟩ : TangentBundle I M) ∈
    (extChartAt I.tangent (⟨x₀, X x₀⟩ : TangentBundle I M)).source
  rw [extChartAt_source, TangentBundle.mem_chart_source_iff]
  have := (extChartAt I x₀).map_target hy
  rwa [extChartAt_source] at this

theorem exists_isOpen_contMDiffOn_flow
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ ε > (0 : ℝ),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I n (fun p : ℝ × M ↦ flow hc p.1 p.2) (Ioo (-ε) ε ×ˢ U) := by
  have hX1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
    hX.of_le (by exact_mod_cast hn)
  set z₀ : E := extChartAt I x₀ x₀ with hz₀
  have htarget : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  obtain ⟨G, hG, r, hr, hrU, hGg⟩ := exists_contDiff_eqOn_ball htarget (mem_extChartAt_target x₀)
    (contDiffOn_vectorField_extChartAt hX x₀)
  obtain ⟨ε, hε, U₀, hU₀, hz₀U₀, φ, hφ, hφ0, hφd⟩ := exists_local_flow_contDiff hG hn z₀
  have hdom : Ioo (-ε) ε ×ˢ U₀ ∈ 𝓝 ((0 : ℝ), z₀) :=
    prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) (hU₀.mem_nhds hz₀U₀)
  have hpre : φ ⁻¹' ball z₀ r ∈ 𝓝 ((0 : ℝ), z₀) := by
    apply (hφ.continuousOn.continuousAt hdom).preimage_mem_nhds
    rw [hφ0 z₀ hz₀U₀]
    exact ball_mem_nhds _ hr
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hpre hdom)
  set U : Set M := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball z₀ δ with hU
  have key : ∀ x ∈ U, ∀ t ∈ Ioo (-δ) δ, ((t, extChartAt I x₀ x) : ℝ × E) ∈ Ioo (-ε) ε ×ˢ U₀ ∧
      φ (t, extChartAt I x₀ x) ∈ ball z₀ r := by
    rintro x ⟨-, hxb⟩ t ht
    have h : ((t, extChartAt I x₀ x) : ℝ × E) ∈ ball ((0 : ℝ), z₀) δ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, mem_ball.mp hxb⟩
      change dist t 0 < δ
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ht
    exact ⟨(hδsub h).2, (hδsub h).1⟩
  have hflow : ∀ p ∈ Ioo (-δ) δ ×ˢ U,
      flow hc p.1 p.2 = (extChartAt I x₀).symm (φ (p.1, extChartAt I x₀ p.2)) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hγ : IsMIntegralCurveOn
        ((extChartAt I x₀).symm ∘ fun s ↦ φ (s, extChartAt I x₀ x)) X (Ioo (-δ) δ) := by
      intro s hs
      obtain ⟨hsU₀, hsball⟩ := key x hx s hs
      refine (hasMFDerivAt_extChartAt_symm_comp ?_ ?_).hasMFDerivWithinAt
      · have hd := hφd _ hsU₀.2 s hsU₀.1
        rwa [hGg hsball] at hd
      · rw [htarget.interior_eq]
        exact hrU hsball
    have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hX1
      ((isMIntegralCurve_flow x).isMIntegralCurveOn _) hγ ?_ ht
    rw [flow_zero, comp_apply, hφ0 _ (key x hx 0 h0).1.2, (extChartAt I x₀).left_inv hx.1]
  refine ⟨U, isOpen_extChartAt_preimage' x₀ isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self hδ⟩, δ, hδ, ContMDiffOn.congr ?_ hflow⟩
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) n
      (fun p : ℝ × M ↦ ((p.1, extChartAt I x₀ p.2) : ℝ × E)) (Ioo (-δ) δ ×ˢ U) := by
    refine contMDiffOn_fst.prodMk_space
      ((contMDiffOn_extChartAt (n := n) (x := x₀)).comp contMDiffOn_snd fun p hp ↦ ?_)
    rw [← extChartAt_source I]
    exact hp.2.1
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) n φ (Ioo (-ε) ε ×ˢ U₀) :=
    contMDiffOn_iff_contDiffOn.mpr hφ
  have h3 : ContMDiffOn 𝓘(ℝ, E) I n (extChartAt I x₀).symm (extChartAt I x₀).target :=
    contMDiffOn_extChartAt_symm x₀
  exact h3.comp (h2.comp h1 fun p hp ↦ (key p.2 hp.2 p.1 hp.1).1)
    fun p hp ↦ hrU (key p.2 hp.2 p.1 hp.1).2

private theorem exists_pos_le_forall_mem_finset {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i, 0 < ε i) : ∃ ε₁ > (0 : ℝ), ∀ i ∈ T, ε₁ ≤ ε i := by
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨i, hi, hi'⟩ := T.exists_mem_eq_inf' h ε
    exact ⟨T.inf' h ε, hi' ▸ hε i, fun i hi ↦ T.inf'_le ε hi⟩

theorem contMDiffAt_flow
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (t : ℝ) (x₀ : M) : ContMDiffAt I I n (flow hc t) x₀ := by
  have hX1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
    hX.of_le (by exact_mod_cast hn)
  choose U hU hxU ε hε hsm using fun y : M ↦ exists_isOpen_contMDiffOn_flow (hc := hc) hX hn y
  have hSc : IsCompact ((fun s ↦ flow hc s x₀) '' uIcc 0 t) :=
    isCompact_uIcc.image (continuous_flow x₀)
  obtain ⟨T, -, hcover⟩ := hSc.elim_nhds_subcover U fun y _ ↦ (hU y).mem_nhds (hxU y)
  obtain ⟨ε₁, hε₁, hle⟩ := exists_pos_le_forall_mem_finset T ε hε
  have hstep : ∀ s ∈ uIcc 0 t, ∀ τ ∈ Ioo (-ε₁) ε₁,
      ContMDiffAt I I n (flow hc τ) (flow hc s x₀) := by
    intro s hs τ hτ
    obtain ⟨y, hy, hsy⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem _ hs))
    have hτ' : τ ∈ Ioo (-ε y) (ε y) := Ioo_subset_Ioo (neg_le_neg (hle y hy)) (hle y hy) hτ
    have hA : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I n (fun p : ℝ × M ↦ flow hc p.1 p.2)
        (τ, flow hc s x₀) :=
      (hsm y).contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds hτ') ((hU y).mem_nhds hsy))
    exact hA.comp (flow hc s x₀) (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨m, hm⟩ := exists_nat_gt (|t| / ε₁)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hτ : t / m ∈ Ioo (-ε₁) ε₁ := by
    rw [mem_Ioo, ← abs_lt, abs_div, Nat.abs_cast, div_lt_iff₀ hm0, mul_comm, ← div_lt_iff₀ hε₁]
    exact hm
  have key : ∀ k : ℕ, k ≤ m → ContMDiffAt I I n (flow hc (k * (t / m))) x₀ := by
    intro k
    induction k with
    | zero =>
      intro
      rw [Nat.cast_zero, zero_mul, flow_zero_eq_id]
      exact contMDiffAt_id
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) * (t / m) ∈ uIcc 0 t := by
        have h1 : (0 : ℝ) ≤ k / m := by positivity
        have h2 : (k : ℝ) / m ≤ 1 := by
          rw [div_le_one hm0]; exact_mod_cast Nat.le_of_succ_le hk
        rw [show (k : ℝ) * (t / m) = (k / m) * t by ring]
        rcases le_total 0 t with ht | ht
        · exact mem_uIcc.mpr (Or.inl ⟨by nlinarith, by nlinarith⟩)
        · exact mem_uIcc.mpr (Or.inr ⟨by nlinarith, by nlinarith⟩)
      have hcomp : flow hc ((k + 1 : ℕ) * (t / m)) = flow hc (t / m) ∘ flow hc (k * (t / m)) := by
        ext x
        rw [comp_apply, ← flow_add hX1]
        congr 1
        push_cast
        ring
      rw [hcomp]
      exact (hstep _ hk' _ hτ).comp x₀ (ih (Nat.le_of_succ_le hk))
  have := key m le_rfl
  rwa [mul_div_cancel₀ _ hm0.ne'] at this

theorem contMDiff_flow
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (t : ℝ) : ContMDiff I I n (flow hc t) :=
  contMDiffAt_flow hX hn t

theorem contMDiff_flow_uncurry
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun p : ℝ × M ↦ flow hc p.1 p.2) := by
  have hX1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
    hX.of_le (by exact_mod_cast hn)
  rintro ⟨t₀, x₀⟩
  obtain ⟨U, hU, hyU, ε, hε, hsm⟩ := exists_isOpen_contMDiffOn_flow (hc := hc) hX hn (flow hc t₀ x₀)
  have h0 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I n (fun p : ℝ × M ↦ flow hc p.1 p.2)
      (0, flow hc t₀ x₀) :=
    hsm.contMDiffAt (prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) (hU.mem_nhds hyU))
  have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n (fun s : ℝ ↦ s - t₀) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)
  have hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) n
      (fun p : ℝ × M ↦ ((p.1 - t₀, flow hc t₀ p.2) : ℝ × M)) (t₀, x₀) :=
    ((hsub _).comp _ contMDiffAt_fst).prodMk ((contMDiffAt_flow hX hn t₀ _).comp _ contMDiffAt_snd)
  refine (ContMDiffAt.comp_of_eq h0 hg (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ ?_)
  change flow hc p.1 p.2 = flow hc (p.1 - t₀) (flow hc t₀ p.2)
  rw [← flow_add hX1, sub_add_cancel]

def flowDiffeomorph (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (t : ℝ) : M ≃ₘ^n⟮I, I⟯ M where
  toEquiv := flowEquiv hc (hX.of_le (by exact_mod_cast hn)) t
  contMDiff_toFun := contMDiff_flow hX hn t
  contMDiff_invFun := contMDiff_flow hX hn (-t)

@[simp]
theorem flowDiffeomorph_apply
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (t : ℝ) (x : M) : flowDiffeomorph hc hX hn t x = flow hc t x := rfl

@[simp]
theorem flowDiffeomorph_symm_apply
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (t : ℝ) (x : M) : (flowDiffeomorph hc hX hn t).symm x = flow hc (-t) x := rfl

theorem coe_flowDiffeomorph
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (t : ℝ) : ⇑(flowDiffeomorph hc hX hn t) = flow hc t := rfl

theorem coe_flowDiffeomorph_symm
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (t : ℝ) : ⇑(flowDiffeomorph hc hX hn t).symm = flow hc (-t) := rfl

theorem flowDiffeomorph_toEquiv
    (hX : ContMDiff I I.tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hn : 1 ≤ n)
    (t : ℝ) : (flowDiffeomorph hc hX hn t).toEquiv = flowEquiv hc (hX.of_le (by exact_mod_cast hn)) t :=
  rfl

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow
