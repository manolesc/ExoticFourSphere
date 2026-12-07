import MonopoleEquations.NeckMetricEstimates.NeckRescaleDeriv
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace NeckRescaleDerivBounds

variable {G Gi : ℝ → ℝ}

theorem contDiffAt_neckCoordinate_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : IsNeckCoordinate G Gi) {f : E → ℝ}
    {p : E} (hf : ContDiffAt ℝ ∞ f p) (hp : f p ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun q => G (f q)) p :=
  (h.contDiffOn.contDiffAt (Ioo_mem_nhds hp.1 hp.2)).comp p hf

theorem contDiffAt_neckCoordinateInv_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : IsNeckCoordinate G Gi) {f : E → ℝ}
    {p : E} (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (fun q => Gi (f q)) p :=
  h.contDiff_inverse.contDiffAt.comp p hf

theorem contDiffOn_neckRescale (h : IsNeckCoordinate G Gi) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => neckRescale G Gi p.1 p.2.1 p.2.2)
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.1} := by
  intro p hp
  obtain ⟨h1, _, h3, h4⟩ := hp
  have c1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) := by fun_prop
  have c2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) := by fun_prop
  have c3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) := by fun_prop
  have a1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2 / q.1) p :=
    c3.contDiffAt.div c1.contDiffAt h1.ne'
  have a2 := contDiffAt_neckCoordinate_comp h a1 (div_mem_Ioo_zero_one h1 ⟨h3, h4⟩)
  have a3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1 / q.1) p :=
    c2.contDiffAt.div c1.contDiffAt h1.ne'
  have a4 := contDiffAt_neckCoordinateInv_comp h (a3.mul a2)
  exact (c2.contDiffAt.mul a4).contDiffWithinAt

theorem exists_pos_le_deriv_neckRescale_and_mul_le (h : IsNeckCoordinate G Gi) (K : ℝ) (hK : 1 ≤ K) : ∃ c > 0, ∀ A A' x, 0 < A →
    A ≤ 2 * K * A' → A' ≤ 2 * K * A → 0 < x → x ≤ 5 / 6 * A →
      c ≤ deriv (neckRescale G Gi A A') x ∧ c * x ≤ neckRescale G Gi A A' x := by
  have hK0 : 0 < K := by linarith
  set Kc : Set (ℝ × ℝ) := Icc (1 / (2 * K)) (2 * K) ×ˢ Icc (1 / (16 * K)) (5 / 6) with hKc_def
  have hKc : IsCompact Kc := isCompact_Icc.prod isCompact_Icc
  have hne : Kc.Nonempty := ⟨(1, 1 / 2), ⟨⟨by rw [div_le_one (by positivity)]; linarith, by linarith⟩,
    ⟨by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith, by norm_num⟩⟩⟩
  have hmem : ∀ q ∈ Kc, 0 < q.1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
    intro q hq
    have a : 0 < 1 / (2 * K) := by positivity
    have b : 0 < 1 / (16 * K) := by positivity
    exact ⟨a.trans_le hq.1.1, b.trans_le hq.2.1, by linarith [hq.2.2]⟩
  have hmaps : MapsTo (fun q : ℝ × ℝ => q.2) Kc (Ioo 0 1) := fun q hq => (hmem q hq).2
  have hGc : ContinuousOn (fun q : ℝ × ℝ => G q.2) Kc :=
    h.contDiffOn.continuousOn.comp continuous_snd.continuousOn hmaps
  have hdGc : ContinuousOn (fun q : ℝ × ℝ => deriv G q.2) Kc :=
    (h.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo one_le_top_withTop).comp continuous_snd.continuousOn hmaps
  have hin : ContinuousOn (fun q : ℝ × ℝ => q.1 * G q.2) Kc := continuous_fst.continuousOn.mul hGc
  have hψ : ContinuousOn (fun q : ℝ × ℝ => q.1 ^ 2 * deriv Gi (q.1 * G q.2) * deriv G q.2) Kc :=
    ((continuous_fst.continuousOn.pow 2).mul
      ((h.contDiff_inverse.continuous_deriv one_le_top_withTop).comp_continuousOn hin)).mul hdGc
  have hφ : ContinuousOn (fun q : ℝ × ℝ => q.1 * Gi (q.1 * G q.2) / q.2) Kc :=
    (continuous_fst.continuousOn.mul (h.contDiff_inverse.continuous.comp_continuousOn hin)).div
      continuous_snd.continuousOn (fun q hq => (hmem q hq).2.1.ne')
  obtain ⟨q1, hq1, hm1⟩ := hKc.exists_isMinOn hne hψ
  obtain ⟨q2, hq2, hm2⟩ := hKc.exists_isMinOn hne hφ
  have hp1 : 0 < q1.1 ^ 2 * deriv Gi (q1.1 * G q1.2) * deriv G q1.2 := by
    have := (hmem q1 hq1).1
    have := deriv_inverse_pos_of_isNeckCoordinate h (q1.1 * G q1.2)
    have := h.deriv_pos _ (hmem q1 hq1).2
    positivity
  have hp2 : 0 < q2.1 * Gi (q2.1 * G q2.2) / q2.2 := by
    have := (hmem q2 hq2).1
    have := (h.inverse_mem_Ioo (q2.1 * G q2.2)).1
    have := (hmem q2 hq2).2.1
    positivity
  refine ⟨min 1 (min (q1.1 ^ 2 * deriv Gi (q1.1 * G q1.2) * deriv G q1.2)
    (q2.1 * Gi (q2.1 * G q2.2) / q2.2)), lt_min one_pos (lt_min hp1 hp2), ?_⟩
  intro A A' x hA h1 h2 hx h3
  have hA' : 0 < A' := by nlinarith
  have hxA : x ∈ Ioo 0 A := ⟨hx, by linarith⟩
  by_cases hs : x ≤ A / (16 * K)
  · have s1 : A / (16 * K) ≤ A / 16 :=
      div_le_div_of_nonneg_left hA.le (by norm_num) (by linarith)
    have s2 : A / (16 * K) ≤ A' / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hev : neckRescale G Gi A A' =ᶠ[𝓝 x] fun y => y := by
      have : Ioo 0 (min (A / 4) (A' / 4)) ∈ 𝓝 x :=
        Ioo_mem_nhds hx (lt_min (by linarith) (by linarith))
      filter_upwards [this] with y hy
      exact neckRescale_eq_self_of_le_quarter h hA hA' hy.1 (hy.2.le.trans (min_le_left _ _))
        (hy.2.le.trans (min_le_right _ _))
    have hd : deriv (neckRescale G Gi A A') x = 1 := by
      rw [hev.deriv_eq, deriv_id'']
    have hv : neckRescale G Gi A A' x = x := hev.self_of_nhds
    rw [hd, hv]
    exact ⟨min_le_left _ _, by nlinarith [min_le_left (1 : ℝ) (min (q1.1 ^ 2 * deriv Gi (q1.1 * G q1.2) * deriv G q1.2)
      (q2.1 * Gi (q2.1 * G q2.2) / q2.2))]⟩
  · push Not at hs
    have hq : (A' / A, x / A) ∈ Kc := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show 1 / (2 * K) ≤ A' / A
        rw [div_le_div_iff₀ (by positivity) hA]; nlinarith
      · show A' / A ≤ 2 * K
        rw [div_le_iff₀ hA]; linarith
      · show 1 / (16 * K) ≤ x / A
        rw [div_lt_iff₀ (by positivity)] at hs
        rw [div_le_div_iff₀ (by positivity) hA]; nlinarith
      · show x / A ≤ 5 / 6
        rw [div_le_iff₀ hA]; linarith
    have e1 := hm1 hq
    have e2 := hm2 hq
    change (_ : ℝ) ≤ _ at e1 e2
    constructor
    · rw [deriv_neckRescale h hA hxA]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans e1)
    · have ev : neckRescale G Gi A A' x = x * (A' / A * Gi (A' / A * G (x / A)) / (x / A)) := by
        rw [neckRescale_apply]; field_simp
      rw [ev]
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans e2)) hx.le
        |>.trans_eq (mul_comm _ _)

end NeckRescaleDerivBounds
end MonopoleEquations
