import MonopoleEquations.WeightedAnalysis.PointEvaluationBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlanePointEvaluation
open WeightedPuncturedPlane

section
variable [Fact ContinuousExtensionProperties] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {σ : W →L[ℝ] W} {s : InnerProductScale (rapidEquivariantSubmodule σ)}

theorem exists_section_seq_tendsto_toCompletedLevel (m : ℕ) (y : s.CompletedLevel m) :
    ∃ u : ℕ → rapidEquivariantSubmodule σ, Tendsto (fun n => s.toCompletedLevel m (u n)) atTop (𝓝 y) := by
  obtain ⟨-, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ) s m m
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.1 (hd y)
  choose u hu using ht
  exact ⟨u, by convert hlim using 1; exact funext hu⟩

theorem continuousOn_evalAt_apply (m : ℕ) (C : ℝ) (hev : ∀ z ∈ originComplement, ‖evalAt s m z‖ ≤ C)
    (hspec : ∀ z ∈ originComplement, ∀ u, evalAt s m z (s.toCompletedLevel m u) = u.1 z) (y : s.CompletedLevel m) :
    ContinuousOn (fun z => evalAt s m z y) originComplement := by
  obtain ⟨u, hlim⟩ := exists_section_seq_tendsto_toCompletedLevel m y
  have hδ := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hU : TendstoUniformlyOn (fun n z => evalAt s m z (s.toCompletedLevel m (u n))) (fun z => evalAt s m z y)
      atTop originComplement := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hc : Tendsto (fun n => C * ‖s.toCompletedLevel m (u n) - y‖) atTop (𝓝 0) := by
      simpa using hδ.const_mul C
    filter_upwards [hc.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_eq_norm, ← map_sub]
    calc ‖evalAt s m x (y - s.toCompletedLevel m (u n))‖ ≤ ‖evalAt s m x‖ * ‖y - s.toCompletedLevel m (u n)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖s.toCompletedLevel m (u n) - y‖ := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (hev x hx) (norm_nonneg _)
      _ < ε := hn
  exact hU.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
    (contDiffOn_val (u n)).continuousOn.congr fun x hx => hspec x hx (u n)))

theorem evalAt_inclusion (m m' : ℕ) (hmm : m ≤ m') (z : ℂ)
    (hs : ∀ u, evalAt s m z (s.toCompletedLevel m u) = u.1 z) (hs' : ∀ u, evalAt s m' z (s.toCompletedLevel m' u) = u.1 z) (y : s.CompletedLevel m') :
    evalAt s m z (s.inclusion m' m y) = evalAt s m' z y := by
  obtain ⟨-, -, hd, -⟩ := (Fact.out : ContinuousExtensionProperties) (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ) s m' m'
  have hincl := (((Fact.out : ContinuousExtensionProperties) (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ) s m' m).2.2.2.2.2.1 hmm).1
  have h := hd.equalizer (g := fun x => evalAt s m z (s.inclusion m' m x)) (h := fun x => evalAt s m' z x)
    ((evalAt s m z).continuous.comp (s.inclusion m' m).continuous) (evalAt s m' z).continuous
    (funext fun u => by simp only [Function.comp_apply, hincl, hs, hs'])
  exact congrFun h y

theorem eq_zero_of_evalAt_eq_zero [Fact ScaleFunctionsProperties] [Fact InclusionProperties] [Fact StandardScaleCompactInjective] (hs : IsStandardScale s) (m : ℕ) (hm : 4 ≤ m)
    (C : ℝ) (hC : 0 ≤ C) (hev : ∀ z ∈ originComplement, ‖evalAt s m z‖ ≤ C * slowWeight z ^ (-(m : ℝ)))
    (hspec : ∀ z ∈ originComplement, ∀ u, evalAt s m z (s.toCompletedLevel m u) = u.1 z) (y : s.CompletedLevel m)
    (hy : ∀ z ∈ originComplement, evalAt s m z y = 0) : y = 0 := by
  obtain ⟨hE0, -⟩ := (Fact.out : ContinuousExtensionProperties) (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ) s 0 0
  have hincl := (((Fact.out : ContinuousExtensionProperties) (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ) s m 0).2.2.2.2.2.1 (Nat.zero_le m)).1
  obtain ⟨u, hlim⟩ := exists_section_seq_tendsto_toCompletedLevel m y
  have hδ := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hint : Integrable (fun z => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.1
  set V := ∫ z, slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2 with hVdef
  have hpt : ∀ n z, ‖(u n).1 z‖ ^ 2 / lengthScale z ^ 2 ≤
      (C * ‖s.toCompletedLevel m (u n) - y‖) ^ 2 * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := by
    intro n z
    have hg := lengthScale_pos_and_one_le_slowWeight z
    have hr4 : 0 ≤ slowWeight z ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hrm0 : 0 ≤ slowWeight z ^ (-(m : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hrm1 : slowWeight z ^ (-(m : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hg.2 (by simp)
    have h4m : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hrm4 : slowWeight z ^ (-(m : ℝ)) ≤ slowWeight z ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hg.2 (by linarith)
    have hsq : (slowWeight z ^ (-(m : ℝ))) ^ 2 ≤ slowWeight z ^ (-4 : ℝ) := by nlinarith
    have hb : ‖(u n).1 z‖ ≤ C * ‖s.toCompletedLevel m (u n) - y‖ * slowWeight z ^ (-(m : ℝ)) := by
      by_cases hz : z ∈ originComplement
      · rw [← hspec z hz (u n), ← sub_zero (evalAt s m z (s.toCompletedLevel m (u n))), ← hy z hz, ← map_sub]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        calc ‖evalAt s m z‖ * ‖s.toCompletedLevel m (u n) - y‖ ≤ C * slowWeight z ^ (-(m : ℝ)) * ‖s.toCompletedLevel m (u n) - y‖ :=
              mul_le_mul_of_nonneg_right (hev z hz) (norm_nonneg _)
          _ = _ := by ring
      · have : z = 0 := by simpa [originComplement] using hz
        have hu0 : (u n).1 z = 0 := by rw [this]; exact (u n).2.2.1
        rw [hu0, norm_zero]; exact mul_nonneg (mul_nonneg hC (norm_nonneg _)) hrm0
    have hell : 0 < lengthScale z ^ 2 := pow_pos hg.1 2
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hell.le
    calc ‖(u n).1 z‖ ^ 2 ≤ (C * ‖s.toCompletedLevel m (u n) - y‖ * slowWeight z ^ (-(m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = (C * ‖s.toCompletedLevel m (u n) - y‖) ^ 2 * (slowWeight z ^ (-(m : ℝ))) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hip : ∀ n, s.innerForm 0 (u n) (u n) ≤ (C * ‖s.toCompletedLevel m (u n) - y‖) ^ 2 * V := by
    intro n
    rw [hs.inner_zero_eq_integral, hVdef, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hint.const_mul _)
      (Eventually.of_forall fun z => ?_)
    · simp only [real_inner_self_eq_norm_sq]; positivity
    · simp only [real_inner_self_eq_norm_sq]; exact hpt n z
  have hV : 0 ≤ V := integral_nonneg fun z => by
    have hg := lengthScale_pos_and_one_le_slowWeight z
    have : 0 ≤ slowWeight z ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hnrm : ∀ n, ‖s.toCompletedLevel 0 (u n)‖ ≤ √V * C * ‖s.toCompletedLevel m (u n) - y‖ := by
    intro n
    rw [hE0, InnerProductScale.levelNorm]
    calc √(s.innerForm 0 (u n) (u n)) ≤ √((C * ‖s.toCompletedLevel m (u n) - y‖) ^ 2 * V) := Real.sqrt_le_sqrt (hip n)
      _ = √V * C * ‖s.toCompletedLevel m (u n) - y‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have h0 : Tendsto (fun n => s.toCompletedLevel 0 (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) hnrm ?_
    simpa using hδ.const_mul (√V * C)
  have h1 := ((s.inclusion m 0).continuous.tendsto y).comp hlim
  simp only [Function.comp_def, hincl] at h1
  have h2 := tendsto_nhds_unique h1 h0
  have hinj := ((Fact.out : InclusionProperties) (rapidEquivariantSubmodule σ) s).1 ((Fact.out : StandardScaleCompactInjective) W σ s hs).2 m 0
    (Nat.zero_le m)
  exact hinj (by rw [h2, map_zero])
end

end PuncturedPlanePointEvaluation
end MonopoleEquations
