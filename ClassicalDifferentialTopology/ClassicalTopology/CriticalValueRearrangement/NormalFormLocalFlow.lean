import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabFlow
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.PartialSumsOfSquares
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {d : ℕ} (lam : ℕ)

def normalFormFlow (t : ℝ) (y : Fin d → ℝ) : Fin d → ℝ := fun i => Real.exp (normalFormSign lam i * t) * y i

@[simp] lemma normalFormFlow_apply (t : ℝ) (y : Fin d → ℝ) (i : Fin d) :
    normalFormFlow lam t y i = Real.exp (normalFormSign lam i * t) * y i := rfl

@[simp] lemma normalFormFlow_zero (y : Fin d → ℝ) : normalFormFlow lam 0 y = y := by
  ext i; simp [normalFormFlow]

@[simp] lemma normalFormFlow_origin (t : ℝ) : normalFormFlow lam t (0 : Fin d → ℝ) = 0 := by
  ext i; simp [normalFormFlow]

lemma hasDerivAt_normalFormFlow (y : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t => normalFormFlow lam t y) (normalFormField lam (normalFormFlow lam t y)) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [normalFormFlow_apply, normalFormField_apply]
  have h := ((hasDerivAt_id t).const_mul (normalFormSign lam i)).exp.mul_const (y i)
  simp only [mul_one, id] at h
  exact h.congr_deriv (by ring)

lemma continuous_normalFormFlow (y : Fin d → ℝ) : Continuous (fun t => normalFormFlow lam t y) :=
  continuous_pi fun _ => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const

def MemUnstableSubspace (y : Fin d → ℝ) : Prop := ∀ i : Fin d, (i : ℕ) < lam → y i = 0

def MemStableSubspace (y : Fin d → ℝ) : Prop := ∀ i : Fin d, lam ≤ (i : ℕ) → y i = 0

lemma normalFormFlow_of_memUnstableSubspace {y : Fin d → ℝ} (hy : MemUnstableSubspace lam y) (t : ℝ) :
    normalFormFlow lam t y = Real.exp t • y := by
  ext i
  simp only [normalFormFlow_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) < lam
  · simp [hy i hi]
  · simp [normalFormSign, hi]

lemma normalFormFlow_of_memStableSubspace {y : Fin d → ℝ} (hy : MemStableSubspace lam y) (t : ℝ) :
    normalFormFlow lam t y = Real.exp (-t) • y := by
  ext i
  simp only [normalFormFlow_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) < lam
  · simp [normalFormSign, hi]
  · simp [hy i (not_lt.1 hi)]

lemma normalFormQuadratic_of_memUnstableSubspace {y : Fin d → ℝ} (hy : MemUnstableSubspace lam y) : normalFormQuadratic lam y = ∑ i, y i ^ 2 := by
  unfold normalFormQuadratic
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < lam
  · simp [hy i hi]
  · simp [normalFormSign, hi]

lemma normalFormQuadratic_of_memStableSubspace {y : Fin d → ℝ} (hy : MemStableSubspace lam y) : normalFormQuadratic lam y = -∑ i, y i ^ 2 := by
  unfold normalFormQuadratic
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < lam
  · simp [normalFormSign, hi]
  · simp [hy i (not_lt.1 hi)]

lemma normalFormQuadratic_smul (c : ℝ) (y : Fin d → ℝ) : normalFormQuadratic lam (c • y) = c ^ 2 * normalFormQuadratic lam y := by
  unfold normalFormQuadratic; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable (S : GradientSlabData I M) {p : M} {lam : ℕ}

structure AdaptedChart (p : M) (lam : ℕ) extends QuadraticFormChart I S.heightFunction p lam where
  mfderiv_vectorField_eq : ∀ x ∈ chart.source,
    mfderiv I 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) chart x (S.vectorField x) = normalFormField lam (chart x)
  source_subset_preimage_Icc : chart.source ⊆ S.heightFunction ⁻¹' Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)

namespace AdaptedChart

variable {S} (Ψ : S.AdaptedChart p lam)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma cutoffField_eq_vectorField {x : M} (hx : x ∈ Ψ.chart.source) : S.cutoffField x = S.vectorField x := by
  rw [S.cutoffField_apply, S.cutoff_eq_one (Ψ.source_subset_preimage_Icc hx), one_smul]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma mfderiv_symm_normalFormField {y : Fin (Module.finrank ℝ E) → ℝ} (hy : y ∈ Ψ.chart.target) :
    mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm y (normalFormField lam y) = S.vectorField (Ψ.chart.symm y) := by
  have hx : Ψ.chart.symm y ∈ Ψ.chart.source := Ψ.chart.map_target hy
  have h1 := Ψ.mfderiv_vectorField_eq _ hx
  rw [Ψ.chart.right_inv hy] at h1
  rw [← h1]
  have h2 := Ψ.mdifferentiable.symm_comp_deriv hx
  rw [Ψ.chart.right_inv hy] at h2
  have := DFunLike.congr_fun h2 (S.vectorField (Ψ.chart.symm y))
  simpa only [ContinuousLinearMap.coe_comp', comp_apply, ContinuousLinearMap.coe_id', id_eq] using this

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma isMIntegralCurveOn_symm_normalFormFlow {x : M} {J : Set ℝ}
    (hin : ∀ s ∈ J, normalFormFlow lam s (Ψ.chart x) ∈ Ψ.chart.target) :
    IsMIntegralCurveOn (fun s => Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x))) S.cutoffField J := by
  intro s hs
  have hy := hin s hs
  have hℓ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) (fun s => normalFormFlow lam s (Ψ.chart x)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalFormField lam (normalFormFlow lam s (Ψ.chart x)))) :=
    (hasDerivAt_normalFormFlow lam (Ψ.chart x) s).hasFDerivAt.hasMFDerivAt
  have hsymm : HasMFDerivAt 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x))
      (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x))) :=
    ((Ψ.contMDiffOn_symm _ hy).mdifferentiableWithinAt (by simp)).mdifferentiableAt
      (Ψ.chart.open_target.mem_nhds hy) |>.hasMFDerivAt
  have hcomp := hsymm.comp s hℓ
  have heq : (mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) I Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x))).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalFormField lam (normalFormFlow lam s (Ψ.chart x)))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (S.cutoffField (Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x)))) := by
    apply ContinuousLinearMap.ext_ring
    simp only [ContinuousLinearMap.coe_comp', comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, one_smul]
    rw [Ψ.mfderiv_symm_normalFormField hy, Ψ.cutoffField_eq_vectorField (Ψ.chart.map_target hy)]
  exact (hcomp.congr_mfderiv heq).hasMFDerivWithinAt

theorem flow_eq_symm_normalFormFlow {x : M} (hx : x ∈ Ψ.chart.source) {t₁ t₂ : ℝ} (h0 : (0 : ℝ) ∈ Ioo t₁ t₂)
    (hin : ∀ s ∈ Ioo t₁ t₂, normalFormFlow lam s (Ψ.chart x) ∈ Ψ.chart.target) {s : ℝ} (hs : s ∈ Ioo t₁ t₂) :
    S.cutoffFlow s x = Ψ.chart.symm (normalFormFlow lam s (Ψ.chart x)) := by
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 S.contMDiff_cutoffField_one
    ((S.isMIntegralCurve_cutoffFlow x).isMIntegralCurveOn _) (Ψ.isMIntegralCurveOn_symm_normalFormFlow hin)
    (by simp only [S.cutoffFlow_zero, normalFormFlow_zero, Ψ.chart.left_inv hx])
  exact h hs

theorem flow_eq_symm_exp_smul_of_memUnstableSubspace {x : M} (hx : x ∈ Ψ.chart.source) (hu : MemUnstableSubspace lam (Ψ.chart x))
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, r • Ψ.chart x ∈ Ψ.chart.target) {s : ℝ} (hs : s ≤ 0) :
    S.cutoffFlow s x = Ψ.chart.symm (Real.exp s • Ψ.chart x) := by
  have hcont : Continuous fun t => normalFormFlow lam t (Ψ.chart x) := continuous_normalFormFlow lam _
  have h0t : normalFormFlow lam 0 (Ψ.chart x) ∈ Ψ.chart.target := by rw [normalFormFlow_zero]; exact Ψ.chart.map_source hx
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ t, |t| < ε → normalFormFlow lam t (Ψ.chart x) ∈ Ψ.chart.target := by
    have := (hcont.continuousAt (x := 0)).preimage_mem_nhds (Ψ.chart.open_target.mem_nhds h0t)
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨ε, hε, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  have hin : ∀ t ∈ Ioo (s - 1) ε, normalFormFlow lam t (Ψ.chart x) ∈ Ψ.chart.target := by
    intro t ht
    rcases le_or_gt t 0 with h | h
    · rw [normalFormFlow_of_memUnstableSubspace lam hu]
      exact hseg _ ⟨(Real.exp_pos t).le, by simpa using Real.exp_le_one_iff.2 h⟩
    · exact hball t (by rw [abs_of_pos h]; exact ht.2)
  rw [Ψ.flow_eq_symm_normalFormFlow hx ⟨by linarith, hε⟩ hin ⟨by linarith, hs.trans_lt hε⟩,
    normalFormFlow_of_memUnstableSubspace lam hu]

theorem heightFunction_flow_of_memUnstableSubspace {x : M} (hx : x ∈ Ψ.chart.source) (hu : MemUnstableSubspace lam (Ψ.chart x))
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, r • Ψ.chart x ∈ Ψ.chart.target) {s : ℝ} (hs : s ≤ 0) :
    S.heightFunction (S.cutoffFlow s x) = S.heightFunction p + Real.exp (2 * s) * ∑ i, (Ψ.chart x i) ^ 2 := by
  have hy : Real.exp s • Ψ.chart x ∈ Ψ.chart.target := hseg _ ⟨(Real.exp_pos s).le, by simpa using hs⟩
  rw [Ψ.flow_eq_symm_exp_smul_of_memUnstableSubspace hx hu hseg hs, Ψ.eq_add_normalFormQuadratic _ (Ψ.chart.map_target hy), Ψ.chart.right_inv hy,
    normalFormQuadratic_smul, normalFormQuadratic_of_memUnstableSubspace lam hu, ← Real.exp_nat_mul]
  norm_num

theorem tendsto_flow_backward_of_memUnstableSubspace {x : M} (hx : x ∈ Ψ.chart.source) (hu : MemUnstableSubspace lam (Ψ.chart x))
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, r • Ψ.chart x ∈ Ψ.chart.target) :
    Tendsto (fun s => S.cutoffFlow s x) atBot (𝓝 p) := by
  have h1 : Tendsto (fun s : ℝ => Real.exp s • Ψ.chart x) atBot (𝓝 0) := by
    rw [show (0 : Fin (Module.finrank ℝ E) → ℝ) = (0 : ℝ) • Ψ.chart x by simp]
    exact Real.tendsto_exp_atBot.smul_const _
  have h2 : Tendsto (fun s : ℝ => Ψ.chart.symm (Real.exp s • Ψ.chart x)) atBot (𝓝 p) := by
    have hc : ContinuousAt Ψ.chart.symm 0 := Ψ.chart.continuousOn_symm.continuousAt
      (Ψ.chart.open_target.mem_nhds Ψ.zero_mem_target)
    have : Ψ.chart.symm 0 = p := by rw [← Ψ.apply_eq_zero, Ψ.chart.left_inv Ψ.mem_source]
    have h3 : Tendsto (fun s : ℝ => Ψ.chart.symm (Real.exp s • Ψ.chart x)) atBot (𝓝 (Ψ.chart.symm 0)) :=
      hc.tendsto.comp h1
    rwa [this] at h3
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with s hs
  exact (Ψ.flow_eq_symm_exp_smul_of_memUnstableSubspace hx hu hseg hs).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma directionalDeriv_sumSqBelow {x : M} (hx : x ∈ Ψ.chart.source) :
    tangentDeriv I (fun x => sumSqBelow lam (Ψ.chart x)) x (S.vectorField x) = -2 * sumSqBelow lam (Ψ.chart x) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x => sumSqBelow lam (Ψ.chart x)) x
      ((weightedSumSqDeriv (fun i => if (i : ℕ) < lam then 1 else 0) (Ψ.chart x)).comp
        (mfderiv I 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) Ψ.chart x)) := by
    have hq : HasFDerivAt (sumSqBelow (d := Module.finrank ℝ E) lam)
        (weightedSumSqDeriv (fun i => if (i : ℕ) < lam then 1 else 0) (Ψ.chart x)) (Ψ.chart x) := by
      rw [sumSqBelow_eq_weightedSumSq]; exact hasFDerivAt_weightedSumSq _ _
    exact hq.hasMFDerivAt.comp x (Ψ.mdifferentiableAt_chart hx).hasMFDerivAt
  rw [tangentDeriv, h1.mfderiv]
  change weightedSumSqDeriv _ (Ψ.chart x) (mfderiv I 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) Ψ.chart x (S.vectorField x)) = _
  rw [Ψ.mfderiv_vectorField_eq x hx, weightedSumSqDeriv_apply, sumSqBelow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < lam
  · simp [hi, normalFormField_apply, normalFormSign]; ring
  · simp [hi, normalFormField_apply, normalFormSign]

theorem sumSqBelow_flow {x : M} {s : ℝ} (hs : s ≤ 0) (hin : ∀ σ ∈ Icc s 0, S.cutoffFlow σ x ∈ Ψ.chart.source) :
    sumSqBelow lam (Ψ.chart (S.cutoffFlow s x)) = Real.exp (-2 * s) * sumSqBelow lam (Ψ.chart x) := by
  set φ : ℝ → ℝ := fun σ => Real.exp (2 * σ) * sumSqBelow lam (Ψ.chart (S.cutoffFlow σ x)) with hφ
  have hderiv : ∀ σ ∈ Icc s 0, HasDerivAt φ 0 σ := by
    intro σ hσ
    have hxσ := hin σ hσ
    have hg : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => sumSqBelow lam (Ψ.chart x)) (S.cutoffFlow σ x) :=
      ((contDiff_sumSqBelow lam).comp_contMDiffAt (Ψ.contMDiffAt hxσ) |>.mdifferentiableAt (by simp))
    have h1 : HasDerivAt (fun σ => sumSqBelow lam (Ψ.chart (S.cutoffFlow σ x)))
        (mfderiv I 𝓘(ℝ, ℝ) (fun x => sumSqBelow lam (Ψ.chart x)) (S.cutoffFlow σ x) (S.cutoffField (S.cutoffFlow σ x))) σ :=
      (S.isMIntegralCurve_cutoffFlow x).hasDerivAt_comp σ hg
    have h1' : HasDerivAt (fun σ => sumSqBelow lam (Ψ.chart (S.cutoffFlow σ x))) (-2 * sumSqBelow lam (Ψ.chart (S.cutoffFlow σ x))) σ := by
      have e : (mfderiv I 𝓘(ℝ, ℝ) (fun x => sumSqBelow lam (Ψ.chart x)) (S.cutoffFlow σ x) (S.cutoffField (S.cutoffFlow σ x)) : ℝ) =
          -2 * sumSqBelow lam (Ψ.chart (S.cutoffFlow σ x)) := by
        rw [Ψ.cutoffField_eq_vectorField hxσ]; exact Ψ.directionalDeriv_sumSqBelow hxσ
      exact h1.congr_deriv e
    have h2 : HasDerivAt (fun σ => Real.exp (2 * σ)) (2 * Real.exp (2 * σ)) σ := by
      have := ((hasDerivAt_id σ).const_mul 2).exp
      simp only [mul_one, id] at this
      exact this.congr_deriv (by ring)
    have := h2.mul h1'
    exact this.congr_deriv (by ring)
  have hconst := constant_of_has_deriv_right_zero (f := φ) (a := s) (b := 0)
    (fun σ hσ => (hderiv σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => (hderiv σ ⟨hσ.1, hσ.2.le⟩).hasDerivWithinAt)
  have h0 := hconst 0 ⟨hs, le_rfl⟩
  simp only [hφ, mul_zero, Real.exp_zero, one_mul, S.cutoffFlow_zero] at h0
  rw [h0, ← mul_assoc, ← Real.exp_add]
  ring_nf
  rw [Real.exp_zero, one_mul]

theorem eventually_memUnstableSubspace_of_tendsto {z : M} (hz : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p))
    {r : ℝ} (hr : 0 < r) :
    ∃ s₀ : ℝ, ∀ s ≤ s₀, S.cutoffFlow s z ∈ Ψ.chart.source ∧
      Ψ.chart (S.cutoffFlow s z) ∈ Metric.ball (0 : Fin (Module.finrank ℝ E) → ℝ) r ∧
      MemUnstableSubspace lam (Ψ.chart (S.cutoffFlow s z)) := by
  set U : Set M := Ψ.chart.source ∩ Ψ.chart ⁻¹' Metric.ball 0 r with hU
  have hUo : IsOpen U := Ψ.chart.continuousOn.isOpen_inter_preimage Ψ.isOpen_source Metric.isOpen_ball
  have hpU : p ∈ U := ⟨Ψ.mem_source, by rw [mem_preimage, Ψ.apply_eq_zero]; exact Metric.mem_ball_self hr⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ s ≤ s₀, S.cutoffFlow s z ∈ U := by
    have := hz.eventually (hUo.mem_nhds hpU)
    rw [Filter.eventually_atBot] at this
    exact this
  refine ⟨s₀, fun s hs => ⟨(hs₀ s hs).1, (hs₀ s hs).2, ?_⟩⟩
  set x := S.cutoffFlow s z with hx
  have hbound : ∀ σ ≤ 0, sumSqBelow lam (Ψ.chart (S.cutoffFlow σ x)) ≤ (Fintype.card (Fin (Module.finrank ℝ E))) * r ^ 2 := by
    intro σ hσ
    have hmem : S.cutoffFlow σ x ∈ U := by rw [hx, ← S.cutoffFlow_add]; exact hs₀ _ (by linarith)
    have hnorm : ‖Ψ.chart (S.cutoffFlow σ x)‖ < r := by simpa using hmem.2
    calc sumSqBelow lam (Ψ.chart (S.cutoffFlow σ x)) ≤ ∑ i, (Ψ.chart (S.cutoffFlow σ x) i) ^ 2 := sumSqBelow_le_sum_sq _ _
      _ ≤ ∑ _i : Fin (Module.finrank ℝ E), r ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 : |Ψ.chart (S.cutoffFlow σ x) i| ≤ ‖Ψ.chart (S.cutoffFlow σ x)‖ := norm_le_pi_norm (Ψ.chart (S.cutoffFlow σ x)) i
          have h2 : |Ψ.chart (S.cutoffFlow σ x) i| < r := h1.trans_lt hnorm
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
      _ = (Fintype.card (Fin (Module.finrank ℝ E))) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hid : ∀ σ ≤ 0, sumSqBelow lam (Ψ.chart (S.cutoffFlow σ x)) = Real.exp (-2 * σ) * sumSqBelow lam (Ψ.chart x) := fun σ hσ =>
    Ψ.sumSqBelow_flow hσ fun τ hτ => by rw [hx, ← S.cutoffFlow_add]; exact (hs₀ _ (by linarith [hτ.2])).1
  have h0 : sumSqBelow lam (Ψ.chart x) = 0 := by
    by_contra hne
    have hpos : 0 < sumSqBelow lam (Ψ.chart x) := lt_of_le_of_ne (sumSqBelow_nonneg _ _) (Ne.symm hne)
    set C := (Fintype.card (Fin (Module.finrank ℝ E))) * r ^ 2
    obtain ⟨σ, hσ, hbig⟩ : ∃ σ ≤ (0 : ℝ), C < Real.exp (-2 * σ) * sumSqBelow lam (Ψ.chart x) := by
      have ht : Tendsto (fun σ : ℝ => Real.exp (-2 * σ) * sumSqBelow lam (Ψ.chart x)) atBot atTop := by
        refine Tendsto.atTop_mul_const hpos ?_
        exact Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
          |>.congr fun σ => by ring)
      have := (ht.eventually (eventually_gt_atTop C)).and (Filter.eventually_le_atBot 0)
      obtain ⟨σ, h1, h2⟩ := this.exists
      exact ⟨σ, h2, h1⟩
    have := hbound σ hσ
    rw [hid σ hσ] at this
    exact absurd (hbig.trans_le this) (lt_irrefl _)
  intro i hi
  have := sq_le_sumSqBelow (Ψ.chart x) hi
  rw [h0] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

theorem flow_eq_symm_exp_neg_smul_of_memStableSubspace {x : M} (hx : x ∈ Ψ.chart.source) (hst : MemStableSubspace lam (Ψ.chart x))
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, r • Ψ.chart x ∈ Ψ.chart.target) {s : ℝ} (hs : 0 ≤ s) :
    S.cutoffFlow s x = Ψ.chart.symm (Real.exp (-s) • Ψ.chart x) := by
  have hcont : Continuous fun t => normalFormFlow lam t (Ψ.chart x) := continuous_normalFormFlow lam _
  have h0t : normalFormFlow lam 0 (Ψ.chart x) ∈ Ψ.chart.target := by rw [normalFormFlow_zero]; exact Ψ.chart.map_source hx
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ t, |t| < ε → normalFormFlow lam t (Ψ.chart x) ∈ Ψ.chart.target := by
    have := (hcont.continuousAt (x := 0)).preimage_mem_nhds (Ψ.chart.open_target.mem_nhds h0t)
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨ε, hε, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  have hin : ∀ t ∈ Ioo (-ε) (s + 1), normalFormFlow lam t (Ψ.chart x) ∈ Ψ.chart.target := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · rw [normalFormFlow_of_memStableSubspace lam hst]
      exact hseg _ ⟨(Real.exp_pos _).le, by rw [Real.exp_le_one_iff]; linarith⟩
    · exact hball t (by rw [abs_of_neg h]; linarith [ht.1])
  rw [Ψ.flow_eq_symm_normalFormFlow hx ⟨by linarith, by linarith⟩ hin ⟨by linarith, by linarith⟩,
    normalFormFlow_of_memStableSubspace lam hst]

theorem heightFunction_flow_of_memStableSubspace {x : M} (hx : x ∈ Ψ.chart.source) (hst : MemStableSubspace lam (Ψ.chart x))
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, r • Ψ.chart x ∈ Ψ.chart.target) {s : ℝ} (hs : 0 ≤ s) :
    S.heightFunction (S.cutoffFlow s x) = S.heightFunction p - Real.exp (-(2 * s)) * ∑ i, (Ψ.chart x i) ^ 2 := by
  have hy : Real.exp (-s) • Ψ.chart x ∈ Ψ.chart.target :=
    hseg _ ⟨(Real.exp_pos _).le, by rw [Real.exp_le_one_iff]; linarith⟩
  rw [Ψ.flow_eq_symm_exp_neg_smul_of_memStableSubspace hx hst hseg hs, Ψ.eq_add_normalFormQuadratic _ (Ψ.chart.map_target hy), Ψ.chart.right_inv hy,
    normalFormQuadratic_smul, normalFormQuadratic_of_memStableSubspace lam hst, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * -s = -(2 * s) by push_cast; ring]
  ring

theorem tendsto_flow_atTop_of_memStableSubspace {x : M} (hx : x ∈ Ψ.chart.source) (hst : MemStableSubspace lam (Ψ.chart x))
    (hseg : ∀ r ∈ Icc (0 : ℝ) 1, r • Ψ.chart x ∈ Ψ.chart.target) :
    Tendsto (fun s => S.cutoffFlow s x) atTop (𝓝 p) := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-s) • Ψ.chart x) atTop (𝓝 0) := by
    rw [show (0 : Fin (Module.finrank ℝ E) → ℝ) = (0 : ℝ) • Ψ.chart x by simp]
    exact (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const _
  have hc : ContinuousAt Ψ.chart.symm 0 := Ψ.chart.continuousOn_symm.continuousAt
    (Ψ.chart.open_target.mem_nhds Ψ.zero_mem_target)
  have : Ψ.chart.symm 0 = p := by rw [← Ψ.apply_eq_zero, Ψ.chart.left_inv Ψ.mem_source]
  have h3 : Tendsto (fun s : ℝ => Ψ.chart.symm (Real.exp (-s) • Ψ.chart x)) atTop (𝓝 (Ψ.chart.symm 0)) :=
    hc.tendsto.comp h1
  rw [this] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
  exact (Ψ.flow_eq_symm_exp_neg_smul_of_memStableSubspace hx hst hseg hs).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma directionalDeriv_sumSqFrom {x : M} (hx : x ∈ Ψ.chart.source) :
    tangentDeriv I (fun x => sumSqFrom lam (Ψ.chart x)) x (S.vectorField x) = 2 * sumSqFrom lam (Ψ.chart x) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x => sumSqFrom lam (Ψ.chart x)) x
      ((weightedSumSqDeriv (fun i => if (i : ℕ) < lam then 0 else 1) (Ψ.chart x)).comp
        (mfderiv I 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) Ψ.chart x)) := by
    have hq : HasFDerivAt (sumSqFrom (d := Module.finrank ℝ E) lam)
        (weightedSumSqDeriv (fun i => if (i : ℕ) < lam then 0 else 1) (Ψ.chart x)) (Ψ.chart x) := by
      rw [sumSqFrom_eq_weightedSumSq]; exact hasFDerivAt_weightedSumSq _ _
    exact hq.hasMFDerivAt.comp x (Ψ.mdifferentiableAt_chart hx).hasMFDerivAt
  rw [tangentDeriv, h1.mfderiv]
  change weightedSumSqDeriv _ (Ψ.chart x) (mfderiv I 𝓘(ℝ, (Fin (Module.finrank ℝ E) → ℝ)) Ψ.chart x (S.vectorField x)) = _
  rw [Ψ.mfderiv_vectorField_eq x hx, weightedSumSqDeriv_apply, sumSqFrom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < lam
  · simp [hi, normalFormField_apply, normalFormSign]
  · simp [hi, normalFormField_apply, normalFormSign]; ring

theorem sumSqFrom_flow {x : M} {s : ℝ} (hs : 0 ≤ s) (hin : ∀ σ ∈ Icc 0 s, S.cutoffFlow σ x ∈ Ψ.chart.source) :
    sumSqFrom lam (Ψ.chart (S.cutoffFlow s x)) = Real.exp (2 * s) * sumSqFrom lam (Ψ.chart x) := by
  set φ : ℝ → ℝ := fun σ => Real.exp (-(2 * σ)) * sumSqFrom lam (Ψ.chart (S.cutoffFlow σ x)) with hφ
  have hderiv : ∀ σ ∈ Icc 0 s, HasDerivAt φ 0 σ := by
    intro σ hσ
    have hxσ := hin σ hσ
    have hg : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x => sumSqFrom lam (Ψ.chart x)) (S.cutoffFlow σ x) :=
      ((contDiff_sumSqFrom lam).comp_contMDiffAt (Ψ.contMDiffAt hxσ) |>.mdifferentiableAt (by simp))
    have h1 : HasDerivAt (fun σ => sumSqFrom lam (Ψ.chart (S.cutoffFlow σ x)))
        (mfderiv I 𝓘(ℝ, ℝ) (fun x => sumSqFrom lam (Ψ.chart x)) (S.cutoffFlow σ x) (S.cutoffField (S.cutoffFlow σ x))) σ :=
      (S.isMIntegralCurve_cutoffFlow x).hasDerivAt_comp σ hg
    have e : (mfderiv I 𝓘(ℝ, ℝ) (fun x => sumSqFrom lam (Ψ.chart x)) (S.cutoffFlow σ x) (S.cutoffField (S.cutoffFlow σ x)) : ℝ) =
        2 * sumSqFrom lam (Ψ.chart (S.cutoffFlow σ x)) := by
      rw [Ψ.cutoffField_eq_vectorField hxσ]; exact Ψ.directionalDeriv_sumSqFrom hxσ
    have h1' := h1.congr_deriv e
    have h2 : HasDerivAt (fun σ => Real.exp (-(2 * σ))) (Real.exp (-(2 * σ)) * (-2)) σ := by
      have h := ((hasDerivAt_id σ).const_mul (-2)).exp
      simp only [mul_one, id] at h
      have e1 : (fun y : ℝ => Real.exp (-2 * y)) = fun σ => Real.exp (-(2 * σ)) := by
        ext y; rw [neg_mul]
      rw [e1, neg_mul] at h
      exact h
    have key : Real.exp (-(2 * σ)) * (-2) * sumSqFrom lam (Ψ.chart (S.cutoffFlow σ x)) +
        Real.exp (-(2 * σ)) * (2 * sumSqFrom lam (Ψ.chart (S.cutoffFlow σ x))) = 0 := by ring
    exact (h2.mul h1').congr_deriv key
  have hconst := constant_of_has_deriv_right_zero (f := φ) (a := 0) (b := s)
    (fun σ hσ => (hderiv σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => (hderiv σ ⟨hσ.1, hσ.2.le⟩).hasDerivWithinAt)
  have h0 := hconst s ⟨hs, le_rfl⟩
  simp only [hφ, mul_zero, neg_zero, Real.exp_zero, one_mul, S.cutoffFlow_zero] at h0
  have hexp : Real.exp (2 * s) * Real.exp (-(2 * s)) = 1 := by rw [← Real.exp_add]; simp
  calc sumSqFrom lam (Ψ.chart (S.cutoffFlow s x)) = Real.exp (2 * s) * (Real.exp (-(2 * s)) * sumSqFrom lam (Ψ.chart (S.cutoffFlow s x))) := by
        rw [← mul_assoc, hexp, one_mul]
    _ = Real.exp (2 * s) * sumSqFrom lam (Ψ.chart x) := by rw [h0]

theorem eventually_memStableSubspace_of_tendsto {z : M} (hz : Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 p))
    {r : ℝ} (hr : 0 < r) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → S.cutoffFlow s z ∈ Ψ.chart.source ∧
      Ψ.chart (S.cutoffFlow s z) ∈ Metric.ball (0 : Fin (Module.finrank ℝ E) → ℝ) r ∧
      MemStableSubspace lam (Ψ.chart (S.cutoffFlow s z)) := by
  set U : Set M := Ψ.chart.source ∩ Ψ.chart ⁻¹' Metric.ball 0 r with hU
  have hUo : IsOpen U := Ψ.chart.continuousOn.isOpen_inter_preimage Ψ.isOpen_source Metric.isOpen_ball
  have hpU : p ∈ U := ⟨Ψ.mem_source, by rw [mem_preimage, Ψ.apply_eq_zero]; exact Metric.mem_ball_self hr⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ s, s₀ ≤ s → S.cutoffFlow s z ∈ U := by
    have := hz.eventually (hUo.mem_nhds hpU)
    rw [Filter.eventually_atTop] at this
    exact this
  refine ⟨s₀, fun s hs => ⟨(hs₀ s hs).1, (hs₀ s hs).2, ?_⟩⟩
  set x := S.cutoffFlow s z with hx
  have hbound : ∀ σ, 0 ≤ σ → sumSqFrom lam (Ψ.chart (S.cutoffFlow σ x)) ≤ (Fintype.card (Fin (Module.finrank ℝ E))) * r ^ 2 := by
    intro σ hσ
    have hmem : S.cutoffFlow σ x ∈ U := by rw [hx, ← S.cutoffFlow_add]; exact hs₀ _ (by linarith)
    have hnorm : ‖Ψ.chart (S.cutoffFlow σ x)‖ < r := by simpa using hmem.2
    calc sumSqFrom lam (Ψ.chart (S.cutoffFlow σ x)) ≤ ∑ i, (Ψ.chart (S.cutoffFlow σ x) i) ^ 2 := sumSqFrom_le_sum_sq _ _
      _ ≤ ∑ _i : Fin (Module.finrank ℝ E), r ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 : |Ψ.chart (S.cutoffFlow σ x) i| ≤ ‖Ψ.chart (S.cutoffFlow σ x)‖ := norm_le_pi_norm (Ψ.chart (S.cutoffFlow σ x)) i
          have h2 : |Ψ.chart (S.cutoffFlow σ x) i| < r := h1.trans_lt hnorm
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
      _ = (Fintype.card (Fin (Module.finrank ℝ E))) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hid : ∀ σ, 0 ≤ σ → sumSqFrom lam (Ψ.chart (S.cutoffFlow σ x)) = Real.exp (2 * σ) * sumSqFrom lam (Ψ.chart x) := fun σ hσ =>
    Ψ.sumSqFrom_flow hσ fun τ hτ => by rw [hx, ← S.cutoffFlow_add]; exact (hs₀ _ (by linarith [hτ.1])).1
  have h0 : sumSqFrom lam (Ψ.chart x) = 0 := by
    by_contra hne
    have hpos : 0 < sumSqFrom lam (Ψ.chart x) := lt_of_le_of_ne (sumSqFrom_nonneg _ _) (Ne.symm hne)
    set C := (Fintype.card (Fin (Module.finrank ℝ E))) * r ^ 2
    obtain ⟨σ, hσ, hbig⟩ : ∃ σ, (0 : ℝ) ≤ σ ∧ C < Real.exp (2 * σ) * sumSqFrom lam (Ψ.chart x) := by
      have ht : Tendsto (fun σ : ℝ => Real.exp (2 * σ) * sumSqFrom lam (Ψ.chart x)) atTop atTop := by
        refine Tendsto.atTop_mul_const hpos ?_
        exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
      have := (ht.eventually (eventually_gt_atTop C)).and (Filter.eventually_ge_atTop 0)
      obtain ⟨σ, h1, h2⟩ := this.exists
      exact ⟨σ, h2, h1⟩
    have := hbound σ hσ
    rw [hid σ hσ] at this
    exact absurd (hbig.trans_le this) (lt_irrefl _)
  intro i hi
  have := sq_le_sumSqFrom (Ψ.chart x) (not_lt.2 hi)
  rw [h0] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

end AdaptedChart

end GradientSlabData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
