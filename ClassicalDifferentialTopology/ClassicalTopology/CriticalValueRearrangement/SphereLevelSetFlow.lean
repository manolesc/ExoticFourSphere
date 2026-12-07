import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormLocalFlow
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IsolatedCriticalPair

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {d : ℕ} (lam : ℕ)

def unstableSphere (ε : ℝ) : Set (Fin d → ℝ) := {y | MemUnstableSubspace lam y ∧ ∑ i, y i ^ 2 = ε ^ 2}

def stableSphere (ε : ℝ) : Set (Fin d → ℝ) := {y | MemStableSubspace lam y ∧ ∑ i, y i ^ 2 = ε ^ 2}

lemma norm_le_of_sum_sq_le {y : Fin d → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∑ i, y i ^ 2 ≤ ε ^ 2) : ‖y‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg hε).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have : y i ^ 2 ≤ ε ^ 2 := (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)).trans h
  exact abs_le_of_sq_le_sq' this hε |> fun h => abs_le.2 h

lemma norm_le_of_mem_unstableSphere {y : Fin d → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hy : y ∈ unstableSphere lam ε) :
    ‖y‖ ≤ ε := norm_le_of_sum_sq_le hε hy.2.le

lemma norm_le_of_mem_stableSphere {y : Fin d → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hy : y ∈ stableSphere lam ε) :
    ‖y‖ ≤ ε := norm_le_of_sum_sq_le hε hy.2.le

lemma memStableSubspace_smul {y : Fin d → ℝ} (hy : MemStableSubspace lam y) (c : ℝ) : MemStableSubspace lam (c • y) :=
  fun i hi => by simp [hy i hi]

lemma memUnstableSubspace_smul {y : Fin d → ℝ} (hy : MemUnstableSubspace lam y) (c : ℝ) : MemUnstableSubspace lam (c • y) :=
  fun i hi => by simp [hy i hi]

lemma sum_sq_smul (c : ℝ) (y : Fin d → ℝ) : ∑ i, (c • y) i ^ 2 = c ^ 2 * ∑ i, y i ^ 2 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [mul_pow]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

namespace AdaptedChart

variable {S : GradientSlabData I M} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam)

theorem image_unstableSphere_subset_levelSetFlowAbove {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target) :
    Ψ.chart.symm '' unstableSphere lam ε ⊆ S.levelSetFlowAbove (S.heightFunction p + ε ^ 2) (S.heightFunction p) := by
  rintro _ ⟨y, hy, rfl⟩
  have hyt : y ∈ Ψ.chart.target := hball (mem_closedBall_zero_iff.2 ((norm_le_of_mem_unstableSphere lam hε.le hy).trans hεR))
  have hx : Ψ.chart.symm y ∈ Ψ.chart.source := Ψ.chart.map_target hyt
  have hΦx : Ψ.chart (Ψ.chart.symm y) = y := Ψ.chart.right_inv hyt
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, r • Ψ.chart (Ψ.chart.symm y) ∈ Ψ.chart.target := by
    intro r hr
    rw [hΦx]
    refine hball (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    calc r * ‖y‖ ≤ 1 * ε := mul_le_mul hr.2 (norm_le_of_mem_unstableSphere lam hε.le hy) (norm_nonneg _) zero_le_one
      _ ≤ R := by rw [one_mul]; exact hεR
  refine ⟨?_, fun t => ?_⟩
  · show S.heightFunction (Ψ.chart.symm y) = S.heightFunction p + ε ^ 2
    rw [Ψ.eq_add_normalFormQuadratic _ hx, hΦx, normalFormQuadratic_of_memUnstableSubspace lam hy.1, hy.2]
  · rcases le_or_gt t 0 with ht | ht
    · rw [Ψ.heightFunction_flow_of_memUnstableSubspace hx (by rw [hΦx]; exact hy.1) hseg ht, hΦx]
      have : 0 ≤ Real.exp (2 * t) * ∑ i, y i ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => sq_nonneg _)
      linarith
    · have h1 : S.heightFunction (Ψ.chart.symm y) ≤ S.heightFunction (S.cutoffFlow t (Ψ.chart.symm y)) := S.heightFunction_le_heightFunction_flow ht.le
      have h2 : S.heightFunction (Ψ.chart.symm y) = S.heightFunction p + ε ^ 2 := by
        rw [Ψ.eq_add_normalFormQuadratic _ hx, hΦx, normalFormQuadratic_of_memUnstableSubspace lam hy.1, hy.2]
      nlinarith [sq_nonneg ε]

theorem mem_image_unstableSphere_of_tendsto {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hball : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (hreg : S.RegularInteriorLevel (S.heightFunction p + ε ^ 2))
    {z : M} (hz : z ∈ S.levelSetFlowAbove (S.heightFunction p + ε ^ 2) (S.heightFunction p)) (hconv : Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p)) :
    z ∈ Ψ.chart.symm '' unstableSphere lam ε := by
  obtain ⟨s₀, hs₀⟩ := Ψ.eventually_memUnstableSubspace_of_tendsto hconv hε
  set s := min s₀ (-1) with hs
  obtain ⟨hxs, -, hxu⟩ := hs₀ s (min_le_left _ _)
  have hsneg : s ≤ -1 := min_le_right _ _
  set x := S.cutoffFlow s z with hx
  set y₀ : Fin (Module.finrank ℝ E) → ℝ := Ψ.chart x with hy₀
  have hFx : S.heightFunction x = S.heightFunction p + ∑ i, y₀ i ^ 2 := by
    rw [Ψ.eq_add_normalFormQuadratic _ hxs, normalFormQuadratic_of_memUnstableSubspace lam hxu]
  have hFx_le : S.heightFunction x ≤ S.heightFunction z := by simpa [hx] using S.heightFunction_flow_le_heightFunction (x := z) (show s ≤ 0 by linarith)
  have hsum_lt : ∑ i, y₀ i ^ 2 < ε ^ 2 := by
    refine lt_of_le_of_ne (by linarith [hz.1]) fun heq => ?_
    have h1 : S.heightFunction (S.cutoffFlow s z) = S.heightFunction p + ε ^ 2 := by rw [← hx, hFx, heq]
    have h2 : S.heightFunction (S.cutoffFlow 0 z) = S.heightFunction p + ε ^ 2 := by rw [S.cutoffFlow_zero]; exact hz.1
    have := hreg.time_eq_of_heightFunction_flow_eq h1 h2
    linarith
  have hsum_pos : 0 < ∑ i, y₀ i ^ 2 := by
    apply sum_sq_pos_of_ne_zero
    intro h0
    have hxp : x = p := Ψ.chart.injOn hxs Ψ.mem_source (by rw [← hy₀, h0, Ψ.apply_eq_zero])
    have : z = p := by
      rw [← S.flow_neg_flow s z, ← hx, hxp, S.flow_eq_self_of_isCriticalPoint Ψ.isCriticalPoint]
    have hFz := hz.1
    rw [this] at hFz
    nlinarith [sq_nonneg ε]
  set ρ := Real.sqrt (∑ i, y₀ i ^ 2) with hρ
  have hρpos : 0 < ρ := Real.sqrt_pos.2 hsum_pos
  have hρsq : ρ ^ 2 = ∑ i, y₀ i ^ 2 := Real.sq_sqrt hsum_pos.le
  have hρε : ρ < ε := by
    rw [hρ, ← Real.sqrt_sq hε.le]; exact Real.sqrt_lt_sqrt hsum_pos.le hsum_lt
  have hy₀norm : ‖y₀‖ ≤ ρ := norm_le_of_sum_sq_le hρpos.le hρsq.symm.le
  set σs := Real.log (ε / ρ) with hσs
  have hσs_pos : 0 < σs := Real.log_pos ((one_lt_div hρpos).2 hρε)
  have hexpσ : Real.exp σs = ε / ρ := by rw [hσs, Real.exp_log (div_pos hε hρpos)]
  set η := Real.log (R / ε) with hη
  have hη_pos : 0 < η := Real.log_pos ((one_lt_div hε).2 hεR)
  have hin : ∀ σ ∈ Ioo (-1 : ℝ) (σs + η), normalFormFlow lam σ y₀ ∈ Ψ.chart.target := by
    intro σ hσ
    rw [normalFormFlow_of_memUnstableSubspace lam hxu]
    refine hball (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos σ)]
    have h1 : Real.exp σ ≤ Real.exp (σs + η) := Real.exp_le_exp.2 hσ.2.le
    have h2 : Real.exp (σs + η) * ρ = R := by
      rw [Real.exp_add, hexpσ, hη, Real.exp_log (div_pos (hε.trans hεR) hε)]
      field_simp
    calc Real.exp σ * ‖y₀‖ ≤ Real.exp (σs + η) * ρ :=
        mul_le_mul h1 hy₀norm (norm_nonneg _) (Real.exp_pos _).le
      _ = R := h2
  have hθσ : S.cutoffFlow σs x = Ψ.chart.symm (Real.exp σs • y₀) := by
    rw [Ψ.flow_eq_symm_normalFormFlow hxs ⟨by norm_num, by linarith⟩ hin ⟨by linarith, by linarith⟩,
      normalFormFlow_of_memUnstableSubspace lam hxu]
  have hyσ : Real.exp σs • y₀ ∈ unstableSphere lam ε := by
    refine ⟨memUnstableSubspace_smul lam hxu _, ?_⟩
    rw [sum_sq_smul, ← hρsq, hexpσ]
    field_simp
  have hyσt : Real.exp σs • y₀ ∈ Ψ.chart.target := by
    have := hin σs ⟨by linarith, by linarith⟩
    rwa [normalFormFlow_of_memUnstableSubspace lam hxu] at this
  have hFσ : S.heightFunction (S.cutoffFlow σs x) = S.heightFunction p + ε ^ 2 := by
    rw [hθσ, Ψ.eq_add_normalFormQuadratic _ (Ψ.chart.map_target hyσt), Ψ.chart.right_inv hyσt,
      normalFormQuadratic_of_memUnstableSubspace lam hyσ.1, hyσ.2]
  have hsum : σs + s = 0 := by
    have h1 : S.heightFunction (S.cutoffFlow (σs + s) z) = S.heightFunction p + ε ^ 2 := by rw [S.cutoffFlow_add, ← hx]; exact hFσ
    have h2 : S.heightFunction (S.cutoffFlow 0 z) = S.heightFunction p + ε ^ 2 := by rw [S.cutoffFlow_zero]; exact hz.1
    exact hreg.time_eq_of_heightFunction_flow_eq h1 h2
  refine ⟨Real.exp σs • y₀, hyσ, ?_⟩
  rw [← hθσ, hx, ← S.cutoffFlow_add, hsum, S.cutoffFlow_zero]

theorem levelSetFlowAbove_eq_image_unstableSphere {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hball : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (hreg : S.RegularInteriorLevel (S.heightFunction p + ε ^ 2))
    (hconv : ∀ z ∈ S.levelSetFlowAbove (S.heightFunction p + ε ^ 2) (S.heightFunction p), Tendsto (fun t => S.cutoffFlow t z) atBot (𝓝 p)) :
    S.levelSetFlowAbove (S.heightFunction p + ε ^ 2) (S.heightFunction p) = Ψ.chart.symm '' unstableSphere lam ε :=
  Subset.antisymm (fun z hz => Ψ.mem_image_unstableSphere_of_tendsto hε hεR hball hreg hz (hconv z hz))
    (Ψ.image_unstableSphere_subset_levelSetFlowAbove hε hεR.le hball)

theorem image_stableSphere_subset_levelSetFlowBelow {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hball : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target) :
    Ψ.chart.symm '' stableSphere lam ε ⊆ S.levelSetFlowBelow (S.heightFunction p - ε ^ 2) (S.heightFunction p) := by
  rintro _ ⟨y, hy, rfl⟩
  have hyt : y ∈ Ψ.chart.target := hball (mem_closedBall_zero_iff.2 ((norm_le_of_mem_stableSphere lam hε.le hy).trans hεR))
  have hx : Ψ.chart.symm y ∈ Ψ.chart.source := Ψ.chart.map_target hyt
  have hΦx : Ψ.chart (Ψ.chart.symm y) = y := Ψ.chart.right_inv hyt
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, r • Ψ.chart (Ψ.chart.symm y) ∈ Ψ.chart.target := by
    intro r hr
    rw [hΦx]
    refine hball (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    calc r * ‖y‖ ≤ 1 * ε := mul_le_mul hr.2 (norm_le_of_mem_stableSphere lam hε.le hy) (norm_nonneg _) zero_le_one
      _ ≤ R := by rw [one_mul]; exact hεR
  have hF0 : S.heightFunction (Ψ.chart.symm y) = S.heightFunction p - ε ^ 2 := by
    rw [Ψ.eq_add_normalFormQuadratic _ hx, hΦx, normalFormQuadratic_of_memStableSubspace lam hy.1, hy.2]; ring
  refine ⟨hF0, fun t => ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · rw [Ψ.heightFunction_flow_of_memStableSubspace hx (by rw [hΦx]; exact hy.1) hseg ht, hΦx]
    have : 0 ≤ Real.exp (-(2 * t)) * ∑ i, y i ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    linarith
  · have h1 : S.heightFunction (S.cutoffFlow t (Ψ.chart.symm y)) ≤ S.heightFunction (Ψ.chart.symm y) := S.heightFunction_flow_le_heightFunction ht.le
    nlinarith [sq_nonneg ε]

theorem mem_image_stableSphere_of_tendsto {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hball : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (hreg : S.RegularInteriorLevel (S.heightFunction p - ε ^ 2))
    {z : M} (hz : z ∈ S.levelSetFlowBelow (S.heightFunction p - ε ^ 2) (S.heightFunction p)) (hconv : Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 p)) :
    z ∈ Ψ.chart.symm '' stableSphere lam ε := by
  obtain ⟨s₀, hs₀⟩ := Ψ.eventually_memStableSubspace_of_tendsto hconv hε
  set s := max s₀ 1 with hs
  obtain ⟨hxs, -, hxst⟩ := hs₀ s (le_max_left _ _)
  have hspos : 1 ≤ s := le_max_right _ _
  set x := S.cutoffFlow s z with hx
  set y₀ : Fin (Module.finrank ℝ E) → ℝ := Ψ.chart x with hy₀
  have hFx : S.heightFunction x = S.heightFunction p - ∑ i, y₀ i ^ 2 := by
    rw [Ψ.eq_add_normalFormQuadratic _ hxs, normalFormQuadratic_of_memStableSubspace lam hxst]; ring
  have hFx_ge : S.heightFunction z ≤ S.heightFunction x := by simpa [hx] using S.heightFunction_le_heightFunction_flow (x := z) (show 0 ≤ s by linarith)
  have hsum_lt : ∑ i, y₀ i ^ 2 < ε ^ 2 := by
    refine lt_of_le_of_ne (by linarith [hz.1]) fun heq => ?_
    have h1 : S.heightFunction (S.cutoffFlow s z) = S.heightFunction p - ε ^ 2 := by rw [← hx, hFx, heq]
    have h2 : S.heightFunction (S.cutoffFlow 0 z) = S.heightFunction p - ε ^ 2 := by rw [S.cutoffFlow_zero]; exact hz.1
    have := hreg.time_eq_of_heightFunction_flow_eq h1 h2
    linarith
  have hsum_pos : 0 < ∑ i, y₀ i ^ 2 := by
    apply sum_sq_pos_of_ne_zero
    intro h0
    have hxp : x = p := Ψ.chart.injOn hxs Ψ.mem_source (by rw [← hy₀, h0, Ψ.apply_eq_zero])
    have : z = p := by
      rw [← S.flow_neg_flow s z, ← hx, hxp, S.flow_eq_self_of_isCriticalPoint Ψ.isCriticalPoint]
    have hFz := hz.1
    rw [this] at hFz
    nlinarith [sq_nonneg ε]
  set ρ := Real.sqrt (∑ i, y₀ i ^ 2) with hρ
  have hρpos : 0 < ρ := Real.sqrt_pos.2 hsum_pos
  have hρsq : ρ ^ 2 = ∑ i, y₀ i ^ 2 := Real.sq_sqrt hsum_pos.le
  have hρε : ρ < ε := by
    rw [hρ, ← Real.sqrt_sq hε.le]; exact Real.sqrt_lt_sqrt hsum_pos.le hsum_lt
  have hy₀norm : ‖y₀‖ ≤ ρ := norm_le_of_sum_sq_le hρpos.le hρsq.symm.le
  set σs := Real.log (ε / ρ) with hσs
  have hσs_pos : 0 < σs := Real.log_pos ((one_lt_div hρpos).2 hρε)
  have hexpσ : Real.exp σs = ε / ρ := by rw [hσs, Real.exp_log (div_pos hε hρpos)]
  set η := Real.log (R / ε) with hη
  have hη_pos : 0 < η := Real.log_pos ((one_lt_div hε).2 hεR)
  have hin : ∀ σ ∈ Ioo (-(σs + η)) (1 : ℝ), normalFormFlow lam σ y₀ ∈ Ψ.chart.target := by
    intro σ hσ
    rw [normalFormFlow_of_memStableSubspace lam hxst]
    refine hball (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-σ) ≤ Real.exp (σs + η) := Real.exp_le_exp.2 (by linarith [hσ.1])
    have h2 : Real.exp (σs + η) * ρ = R := by
      rw [Real.exp_add, hexpσ, hη, Real.exp_log (div_pos (hε.trans hεR) hε)]
      field_simp
    calc Real.exp (-σ) * ‖y₀‖ ≤ Real.exp (σs + η) * ρ :=
        mul_le_mul h1 hy₀norm (norm_nonneg _) (Real.exp_pos _).le
      _ = R := h2
  have hθσ : S.cutoffFlow (-σs) x = Ψ.chart.symm (Real.exp σs • y₀) := by
    rw [Ψ.flow_eq_symm_normalFormFlow hxs ⟨by linarith, by norm_num⟩ hin ⟨by linarith, by linarith⟩,
      normalFormFlow_of_memStableSubspace lam hxst, neg_neg]
  have hyσ : Real.exp σs • y₀ ∈ stableSphere lam ε := by
    refine ⟨memStableSubspace_smul lam hxst _, ?_⟩
    rw [sum_sq_smul, ← hρsq, hexpσ]
    field_simp
  have hyσt : Real.exp σs • y₀ ∈ Ψ.chart.target := by
    have := hin (-σs) ⟨by linarith, by linarith⟩
    rwa [normalFormFlow_of_memStableSubspace lam hxst, neg_neg] at this
  have hFσ : S.heightFunction (S.cutoffFlow (-σs) x) = S.heightFunction p - ε ^ 2 := by
    rw [hθσ, Ψ.eq_add_normalFormQuadratic _ (Ψ.chart.map_target hyσt), Ψ.chart.right_inv hyσt,
      normalFormQuadratic_of_memStableSubspace lam hyσ.1, hyσ.2]; ring
  have hsum : -σs + s = 0 := by
    have h1 : S.heightFunction (S.cutoffFlow (-σs + s) z) = S.heightFunction p - ε ^ 2 := by rw [S.cutoffFlow_add, ← hx]; exact hFσ
    have h2 : S.heightFunction (S.cutoffFlow 0 z) = S.heightFunction p - ε ^ 2 := by rw [S.cutoffFlow_zero]; exact hz.1
    exact hreg.time_eq_of_heightFunction_flow_eq h1 h2
  refine ⟨Real.exp σs • y₀, hyσ, ?_⟩
  rw [← hθσ, hx, ← S.cutoffFlow_add, hsum, S.cutoffFlow_zero]

theorem levelSetFlowBelow_eq_image_stableSphere {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hball : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target)
    (hreg : S.RegularInteriorLevel (S.heightFunction p - ε ^ 2))
    (hconv : ∀ z ∈ S.levelSetFlowBelow (S.heightFunction p - ε ^ 2) (S.heightFunction p), Tendsto (fun t => S.cutoffFlow t z) atTop (𝓝 p)) :
    S.levelSetFlowBelow (S.heightFunction p - ε ^ 2) (S.heightFunction p) = Ψ.chart.symm '' stableSphere lam ε :=
  Subset.antisymm (fun z hz => Ψ.mem_image_stableSphere_of_tendsto hε hεR hball hreg hz (hconv z hz))
    (Ψ.image_stableSphere_subset_levelSetFlowBelow hε hεR.le hball)

end AdaptedChart

namespace IsolatedCriticalPair

variable {S : GradientSlabData I M} {p q : M} {b : ℝ} [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma of_level (T : S.IsolatedCriticalPair p q b) {b' : ℝ} (h₁ : S.heightFunction p < b') (h₂ : b' < S.heightFunction q) : S.IsolatedCriticalPair p q b' :=
  { isCriticalPoint_lower := T.isCriticalPoint_lower, isCriticalPoint_upper := T.isCriticalPoint_upper, lower_mem_innerWindow := T.lower_mem_innerWindow,
    upper_mem_innerWindow := T.upper_mem_innerWindow, lower_lt_level := h₁, level_lt_upper := h₂, eq_or_eq_of_isCriticalPoint := T.eq_or_eq_of_isCriticalPoint }

theorem levelSetFlowAbove_eq_image_unstableSphere (T : S.IsolatedCriticalPair p q b) {lam : ℕ} (Ψ : S.AdaptedChart p lam)
    {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hball : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target) (hq : S.heightFunction p + ε ^ 2 < S.heightFunction q) :
    S.levelSetFlowAbove (S.heightFunction p + ε ^ 2) (S.heightFunction p) = Ψ.chart.symm '' unstableSphere lam ε := by
  have T' : S.IsolatedCriticalPair p q (S.heightFunction p + ε ^ 2) := T.of_level (by nlinarith) hq
  exact Ψ.levelSetFlowAbove_eq_image_unstableSphere hε hεR hball T'.regularInteriorLevel_level fun z hz => T'.tendsto_flow_backward_of_mem_levelSetFlowAbove hz

theorem levelSetFlowBelow_eq_image_stableSphere (T : S.IsolatedCriticalPair p q b) {lam : ℕ} (Ψ : S.AdaptedChart q lam)
    {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hball : Metric.closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target) (hp : S.heightFunction p < S.heightFunction q - ε ^ 2) :
    S.levelSetFlowBelow (S.heightFunction q - ε ^ 2) (S.heightFunction q) = Ψ.chart.symm '' stableSphere lam ε := by
  have T' : S.IsolatedCriticalPair p q (S.heightFunction q - ε ^ 2) := T.of_level hp (by nlinarith)
  exact Ψ.levelSetFlowBelow_eq_image_stableSphere hε hεR hball T'.regularInteriorLevel_level fun z hz => T'.tendsto_flow_atTop_of_mem_levelSetFlowBelow hz

end IsolatedCriticalPair

end GradientSlabData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
