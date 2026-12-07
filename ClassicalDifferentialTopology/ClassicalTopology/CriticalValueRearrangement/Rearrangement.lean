import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.FlowInvariantFunction
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CrossingTimeSmoothness
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.MonotoneReparametrization
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem IsGradientAdaptedField.noConnectingTrajectory_of_lt {F : M → ℝ} {ξ : (x : M) → TangentSpace I x}
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hgl : IsGradientAdaptedField I F ξ) {p q : M} (h : F q < F p) :
    NoConnectingTrajectory ξ p q := by
  rintro ⟨γ, hγ, hp, hq⟩
  have hmono : Monotone (F ∘ γ) := by
    refine monotone_of_deriv_nonneg (fun t => ?_) fun t => ?_
    · exact (hγ.hasDerivAt_comp t (hF.mdifferentiableAt (by simp))).differentiableAt
    · rw [(hγ.hasDerivAt_comp t (hF.mdifferentiableAt (by simp))).deriv]; exact hgl.directionalDeriv_nonneg _
  have h1 : Tendsto (F ∘ γ) atBot (𝓝 (F p)) := (hF.continuous.tendsto p).comp hp
  have h2 : Tendsto (F ∘ γ) atTop (𝓝 (F q)) := (hF.continuous.tendsto q).comp hq
  have : F p ≤ F q := by
    refine le_of_tendsto_of_tendsto (h1.comp tendsto_neg_atTop_atBot) h2 ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact hmono (show -t ≤ t by linarith)
  exact absurd h (not_lt.2 this)

namespace GradientSlabData

variable {S : GradientSlabData I M} {b : ℝ} {p q : M}

namespace IsolatedCriticalPair

variable (T : S.IsolatedCriticalPair p q b)
include T

theorem exists_rearrangement (hK : NoConnectingTrajectory S.vectorField p q) {a a' : ℝ}
    (ha : a ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)) (ha' : a' ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ G ∧ G p = a ∧ G q = a' ∧
      (∀ x, ∃ g : ℝ → ℝ, StrictMono g ∧ (∀ s, s ≤ S.lower + 2 * S.margin → g s = s) ∧
        (∀ s, S.upper - 2 * S.margin ≤ s → g s = s) ∧ G x = g (S.heightFunction x)) ∧
      (∀ x, IsCriticalPoint I G x ↔ IsCriticalPoint I S.heightFunction x) ∧
      (∀ z, IsCriticalPoint I S.heightFunction z → ∃ c : ℝ, G =ᶠ[𝓝 z] fun x => S.heightFunction x + c) ∧
      IsGradientAdaptedField I G S.vectorField := by
  have hb := T.regularInteriorLevel_level
  obtain ⟨μ, hμ01, hμsm, hμξ, hμinv, hμp, hμq⟩ := T.exists_flowInvariant_separating_function hK hb.contMDiffOn_levelProjection
  set L := S.lower + 2 * S.margin with hL
  set R := S.upper - 2 * S.margin with hR
  obtain ⟨G₀, hG₀s, hG₀', hG₀L, hG₀R, η₀, hη₀, hG₀c⟩ :=
    exists_deriv_pos_eq_id_outside_eq_add_near (L := L) (c := S.heightFunction p) (R := R) (a := a) T.lower_mem_innerWindow.1 T.lower_mem_innerWindow.2 ha.1 ha.2
  obtain ⟨G₁, hG₁s, hG₁', hG₁L, hG₁R, η₁, hη₁, hG₁c⟩ :=
    exists_deriv_pos_eq_id_outside_eq_add_near (L := L) (c := S.heightFunction q) (R := R) (a := a') T.upper_mem_innerWindow.1 T.upper_mem_innerWindow.2 ha'.1 ha'.2
  let comb : ℝ → ℝ → ℝ := fun y s => (1 - y) * G₀ s + y * G₁ s
  let G : M → ℝ := fun x => comb (μ x) (S.heightFunction x)
  have hG_def : ∀ x, G x = (1 - μ x) * G₀ (S.heightFunction x) + μ x * G₁ (S.heightFunction x) := fun x => rfl
  have hGF_le : ∀ x, S.heightFunction x ≤ L → G x = S.heightFunction x := fun x hx => convexComb_eq_self_of_le hG₀L hG₁L (μ x) _ hx
  have hGF_ge : ∀ x, R ≤ S.heightFunction x → G x = S.heightFunction x := fun x hx => convexComb_eq_self_of_ge hG₀R hG₁R (μ x) _ hx
  have hwin : ∀ x, S.heightFunction x ∉ Ioo (S.lower + S.margin) (S.upper - S.margin) → G =ᶠ[𝓝 x] S.heightFunction := by
    intro x hx
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx | hx
    · have : ∀ᶠ y in 𝓝 x, S.heightFunction y < L :=
        S.contMDiff_heightFunction.continuous.continuousAt.eventually (Iio_mem_nhds (by rw [hL]; linarith [S.margin_pos]))
      filter_upwards [this] with y hy using hGF_le y hy.le
    · have : ∀ᶠ y in 𝓝 x, R < S.heightFunction y :=
        S.contMDiff_heightFunction.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hR]; linarith [S.margin_pos]))
      filter_upwards [this] with y hy using hGF_ge y hy.le
  have hGsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ G := by
    intro x
    by_cases hxw : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)
    · have h2 : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => (S.heightFunction y, μ y)) x :=
        (S.contMDiff_heightFunction x).prodMk_space (hμsm x hxw)
      exact (contDiff_convexComb hG₀s hG₁s).comp_contMDiffAt h2
    · exact (S.contMDiff_heightFunction x).congr_of_eventuallyEq (hwin x hxw)
  have hGp : G =ᶠ[𝓝 p] fun x => S.heightFunction x + (a - S.heightFunction p) := by
    have h1 : ∀ᶠ x in 𝓝 p, |S.heightFunction x - S.heightFunction p| < η₀ := by
      have := S.contMDiff_heightFunction.continuous.continuousAt (x := p)
      have h := (continuous_abs.continuousAt.comp (this.sub continuousAt_const) :
        ContinuousAt (fun x => |S.heightFunction x - S.heightFunction p|) p)
      exact h.eventually (Iio_mem_nhds (by simpa using hη₀))
    filter_upwards [hμp, h1] with x hx hx'
    rw [hG_def, hx, hG₀c _ hx']; ring
  have hGq : G =ᶠ[𝓝 q] fun x => S.heightFunction x + (a' - S.heightFunction q) := by
    have h1 : ∀ᶠ x in 𝓝 q, |S.heightFunction x - S.heightFunction q| < η₁ := by
      have := S.contMDiff_heightFunction.continuous.continuousAt (x := q)
      have h := (continuous_abs.continuousAt.comp (this.sub continuousAt_const) :
        ContinuousAt (fun x => |S.heightFunction x - S.heightFunction q|) q)
      exact h.eventually (Iio_mem_nhds (by simpa using hη₁))
    filter_upwards [hμq, h1] with x hx hx'
    rw [hG_def, hx, hG₁c _ hx']; ring
  have hcrit_loc : ∀ z, IsCriticalPoint I S.heightFunction z → ∃ c : ℝ, G =ᶠ[𝓝 z] fun x => S.heightFunction x + c := by
    intro z hz
    by_cases hzw : S.heightFunction z ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)
    · rcases T.eq_or_eq_of_isCriticalPoint z hz hzw with rfl | rfl
      · exact ⟨_, hGp⟩
      · exact ⟨_, hGq⟩
    · exact ⟨0, by simpa using hwin z hzw⟩
  have hDG : ∀ x, S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) →
      tangentDeriv I G x (S.vectorField x) = ((1 - μ x) * deriv G₀ (S.heightFunction x) + μ x * deriv G₁ (S.heightFunction x)) * tangentDeriv I S.heightFunction x (S.vectorField x) := by
    intro x hxw
    have heq : (G ∘ fun t => S.cutoffFlow t x) = fun t => comb (μ x) (S.heightFunction (S.cutoffFlow t x)) := by
      ext t; simp only [comp_apply, hG_def, hμinv]; rfl
    have h1 : HasDerivAt (G ∘ fun t => S.cutoffFlow t x) (mfderiv I 𝓘(ℝ, ℝ) G (S.cutoffFlow 0 x) (S.cutoffField (S.cutoffFlow 0 x))) 0 :=
      (S.isMIntegralCurve_cutoffFlow x).hasDerivAt_comp 0 ((hGsm _).mdifferentiableAt (by simp))
    have h2 : HasDerivAt (fun t => comb (μ x) (S.heightFunction (S.cutoffFlow t x)))
        (((1 - μ x) * deriv G₀ (S.heightFunction (S.cutoffFlow 0 x)) + μ x * deriv G₁ (S.heightFunction (S.cutoffFlow 0 x))) * S.derivAlongCutoffField (S.cutoffFlow 0 x)) 0 :=
      (hasDerivAt_convexComb_left hG₀s hG₁s _ (μ x)).comp 0 (S.hasDerivAt_heightFunction_flow x 0)
    rw [heq] at h1
    have h3 := h1.unique h2
    rw [S.cutoffFlow_zero, S.cutoffField_apply, map_smul, S.derivAlongCutoffField_eq] at h3
    have h4 : S.cutoff (S.heightFunction x) * tangentDeriv I G x (S.vectorField x) =
        ((1 - μ x) * deriv G₀ (S.heightFunction x) + μ x * deriv G₁ (S.heightFunction x)) * (S.cutoff (S.heightFunction x) * tangentDeriv I S.heightFunction x (S.vectorField x)) := h3
    have hc : S.cutoff (S.heightFunction x) ≠ 0 := (S.cutoff_pos hxw).ne'
    field_simp at h4
    linarith [h4]
  have hcrit : ∀ x, IsCriticalPoint I G x ↔ IsCriticalPoint I S.heightFunction x := by
    intro x
    by_cases hxw : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)
    · constructor
      · intro hGx
        by_contra hFx
        have hpos : 0 < tangentDeriv I G x (S.vectorField x) := by
          rw [hDG x hxw]
          exact mul_pos (convexComb_partial_pos hG₀' hG₁' _ (hμ01 x)) (S.isGradientLike.directionalDeriv_pos x hFx)
        rw [directionalDeriv_eq_zero_of_isCriticalPoint hGx] at hpos
        exact lt_irrefl 0 hpos
      · intro hFx
        obtain ⟨c, hc⟩ := hcrit_loc x hFx
        exact (isCriticalPoint_congr_add_const ((hGsm x).mdifferentiableAt (by simp))
          (S.mdifferentiable_heightFunction x) hc).2 hFx
    · unfold IsCriticalPoint
      rw [(hwin x hxw).mfderiv_eq]
  refine ⟨G, hGsm, ?_, ?_, fun x => ?_, hcrit, hcrit_loc, ⟨fun x hx => ?_, fun z hz => ?_⟩⟩
  · have := hGp.self_of_nhds; simp only at this; rw [this]; ring
  · have := hGq.self_of_nhds; simp only at this; rw [this]; ring
  · refine ⟨comb (μ x), strictMono_of_forall_deriv_pos (convexComb_deriv_pos hG₀s hG₁s hG₀' hG₁' (hμ01 x)),
      fun s hs => convexComb_eq_self_of_le hG₀L hG₁L (μ x) s hs,
      fun s hs => convexComb_eq_self_of_ge hG₀R hG₁R (μ x) s hs, rfl⟩
  · have hFx : ¬ IsCriticalPoint I S.heightFunction x := fun h => hx ((hcrit x).2 h)
    by_cases hxw : S.heightFunction x ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)
    · rw [hDG x hxw]
      exact mul_pos (convexComb_partial_pos hG₀' hG₁' _ (hμ01 x)) (S.isGradientLike.directionalDeriv_pos x hFx)
    · have : tangentDeriv I G x (S.vectorField x) = tangentDeriv I S.heightFunction x (S.vectorField x) := by rw [tangentDeriv, tangentDeriv, (hwin x hxw).mfderiv_eq]; rfl
      rw [this]; exact S.isGradientLike.directionalDeriv_pos x hFx
  · have hzF : IsCriticalPoint I S.heightFunction z := (hcrit z).1 hz
    obtain ⟨c, hc⟩ := hcrit_loc z hzF
    obtain ⟨U, hUz, hUo, hU⟩ : ∃ U, z ∈ U ∧ IsOpen U ∧ ∀ x ∈ U, G x = S.heightFunction x + c := by
      obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1 hc
      exact ⟨U, hzU, hUo, fun x hx => hU hx⟩
    obtain ⟨Ψ, hΨ⟩ := S.isGradientLike.exists_normalFormChart z hzF
    have hidx : negativeIndex (secondDeriv I G z) = negativeIndex (secondDeriv I S.heightFunction z) := by
      rw [secondDeriv_congr_add_const hc]
    have key : ∀ lam, lam = negativeIndex (secondDeriv I S.heightFunction z) →
        ∃ Ψ' : QuadraticFormChart I G z lam, ∀ x ∈ Ψ'.chart.source,
          mfderiv I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) Ψ'.chart x (S.vectorField x) = normalFormField lam (Ψ'.chart x) := by
      rintro lam rfl
      refine ⟨Ψ.congrAddConst U hUo hUz hU, fun x hx => ?_⟩
      rw [QuadraticFormChart.congrAddConst_chart_source] at hx
      rw [QuadraticFormChart.congrAddConst_coe_chart]
      exact hΨ x hx.1
    exact key _ hidx

end IsolatedCriticalPair

end GradientSlabData

theorem exists_rearrangement {F : M → ℝ} {ξ : (x : M) → TangentSpace I x}
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F)
    (hξ : ContMDiff I I.tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle I M)))
    (hgl : IsGradientAdaptedField I F ξ) {a₀ b₀ : ℝ} (hK : IsCompact (F ⁻¹' Icc a₀ b₀))
    {p q : M} (hp : IsCriticalPoint I F p) (hq : IsCriticalPoint I F q)
    (hpv : F p ∈ Ioo a₀ b₀) (hqv : F q ∈ Ioo a₀ b₀) (hne : F p ≠ F q)
    (honly : ∀ z, IsCriticalPoint I F z → F z ∈ Ioo a₀ b₀ → z = p ∨ z = q)
    (hKpq : NoConnectingTrajectory ξ p q) (hKqp : NoConnectingTrajectory ξ q p)
    {a a' : ℝ} (ha : a ∈ Ioo a₀ b₀) (ha' : a' ∈ Ioo a₀ b₀) :
    ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ G ∧ G p = a ∧ G q = a' ∧
      (∃ η > 0, ∀ x, ∃ g : ℝ → ℝ, StrictMono g ∧ (∀ s, s ≤ a₀ + η → g s = s) ∧
        (∀ s, b₀ - η ≤ s → g s = s) ∧ G x = g (F x)) ∧
      (∀ x, IsCriticalPoint I G x ↔ IsCriticalPoint I F x) ∧
      (∀ z, IsCriticalPoint I F z → ∃ c : ℝ, G =ᶠ[𝓝 z] fun x => F x + c) ∧
      IsGradientAdaptedField I G ξ := by
  set m₁ := min (min (F p) (F q)) (min a a') with hm₁
  set m₂ := max (max (F p) (F q)) (max a a') with hm₂
  have hm₁a : a₀ < m₁ := by simp only [hm₁, lt_min_iff]; exact ⟨⟨hpv.1, hqv.1⟩, ha.1, ha'.1⟩
  have hm₂b : m₂ < b₀ := by simp only [hm₂, max_lt_iff]; exact ⟨⟨hpv.2, hqv.2⟩, ha.2, ha'.2⟩
  set δ := min (m₁ - a₀) (b₀ - m₂) / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ₁ : a₀ + 2 * δ < m₁ := by
    have : δ ≤ (m₁ - a₀) / 3 := by rw [hδ]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hδ₂ : m₂ < b₀ - 2 * δ := by
    have : δ ≤ (b₀ - m₂) / 3 := by rw [hδ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hin : ∀ s, m₁ ≤ s → s ≤ m₂ → s ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) := fun s h1 h2 =>
    ⟨hδ₁.trans_le h1, h2.trans_lt hδ₂⟩
  have hpin : F p ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) :=
    hin _ ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans' (le_max_left _ _))
  have hqin : F q ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) :=
    hin _ ((min_le_left _ _).trans (min_le_right _ _)) ((le_max_left _ _).trans' (le_max_right _ _))
  have hain : a ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) :=
    hin _ ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_right _ _).trans' (le_max_left _ _))
  have ha'in : a' ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) :=
    hin _ ((min_le_right _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans' (le_max_right _ _))
  let S : GradientSlabData I M :=
    { heightFunction := F, vectorField := ξ, lower := a₀, upper := b₀, margin := δ, contMDiff_heightFunction := hF, contMDiff_vectorField := hξ,
      isGradientLike := hgl, margin_pos := hδpos, lower_add_two_mul_margin_lt_upper_sub := by linarith [hpin.1, hpin.2], isCompact_preimage_Icc := hK }
  have honly' : ∀ z, IsCriticalPoint I S.heightFunction z → S.heightFunction z ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) → z = p ∨ z = q :=
    fun z hz hw => honly z hz ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have main : ∀ {p q : M} {a a' : ℝ}, IsCriticalPoint I F p → IsCriticalPoint I F q →
      F p ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) → F q ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) → F p < F q →
      (∀ z, IsCriticalPoint I S.heightFunction z → S.heightFunction z ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) → z = p ∨ z = q) →
      NoConnectingTrajectory ξ p q →
      a ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) → a' ∈ Ioo (a₀ + 2 * δ) (b₀ - 2 * δ) →
      ∃ G : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ G ∧ G p = a ∧ G q = a' ∧
        (∃ η > 0, ∀ x, ∃ g : ℝ → ℝ, StrictMono g ∧ (∀ s, s ≤ a₀ + η → g s = s) ∧
          (∀ s, b₀ - η ≤ s → g s = s) ∧ G x = g (F x)) ∧
        (∀ x, IsCriticalPoint I G x ↔ IsCriticalPoint I F x) ∧
        (∀ z, IsCriticalPoint I F z → ∃ c : ℝ, G =ᶠ[𝓝 z] fun x => F x + c) ∧
        IsGradientAdaptedField I G ξ := by
    intro p q a a' hp hq hpin hqin hlt honly' hKpq hain ha'in
    have T : S.IsolatedCriticalPair p q ((F p + F q) / 2) :=
      { isCriticalPoint_lower := hp, isCriticalPoint_upper := hq, lower_mem_innerWindow := hpin, upper_mem_innerWindow := hqin,
        lower_lt_level := by show F p < _; linarith, level_lt_upper := by show _ < F q; linarith, eq_or_eq_of_isCriticalPoint := honly' }
    obtain ⟨G, h1, h2, h3, h4, h5, h6, h7⟩ := T.exists_rearrangement hKpq hain ha'in
    exact ⟨G, h1, h2, h3, ⟨2 * δ, by linarith, h4⟩, h5, h6, h7⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact main hp hq hpin hqin hlt honly' hKpq hain ha'in
  · obtain ⟨G, h1, h2, h3, h4, h5, h6, h7⟩ :=
      main hq hp hqin hpin hlt (fun z hz hw => (honly' z hz hw).symm) hKqp ha'in hain
    exact ⟨G, h1, h3, h2, h4, h5, h6, h7⟩

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
