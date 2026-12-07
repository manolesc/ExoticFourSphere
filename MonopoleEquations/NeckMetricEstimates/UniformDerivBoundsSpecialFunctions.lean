import MonopoleEquations.NeckMetricEstimates.ExpPolynomialWeightBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
open UniformDerivBoundsCalculus

theorem uniformDerivBoundsSpecialFunctions_of_closed [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] : UniformDerivBoundsSpecialFunctions := by
  intro ι E _ _ k S w c hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg hgc
    obtain ⟨C, -, hC⟩ := exists_norm_le_mul_weight hg
    have hm : ∀ i, ∀ x ∈ S i, g i x ∈ Icc c C := fun i x hx =>
      ⟨hgc i x hx, le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC i x hx)⟩
    have hKU : Icc c C ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le hc hy.1
    refine ⟨hasUniformDerivBounds_comp_of_mem_compact _ _ isCompact_Icc isOpen_Ioi hKU Real.log
        (fun y hy => Real.contDiffAt_log.2 (ne_of_gt hy)) g hg hm,
      hasUniformDerivBounds_comp_of_mem_compact _ _ isCompact_Icc isOpen_Ioi hKU (fun y : ℝ => y⁻¹)
        (fun y hy => contDiffAt_inv ℝ (ne_of_gt hy)) g hg hm,
      hasUniformDerivBounds_comp_of_mem_compact _ _ isCompact_Icc isOpen_Ioi hKU Real.sqrt
        (fun y hy => Real.contDiffAt_sqrt (ne_of_gt hy)) g hg hm,
      fun p => hasUniformDerivBounds_comp_of_mem_compact _ _ isCompact_Icc isOpen_Ioi hKU (fun y : ℝ => y ^ p)
        (fun y hy => Real.contDiffAt_rpow_const_of_ne (ne_of_gt hy)) g hg hm⟩
  · intro g hg
    obtain ⟨C, -, hC⟩ := exists_norm_le_mul_weight hg
    have hm : ∀ i, ∀ x ∈ S i, g i x ∈ Icc (-C) C := fun i x hx =>
      abs_le.mp (by simpa [Real.norm_eq_abs] using hC i x hx)
    exact hasUniformDerivBounds_comp_of_mem_compact _ univ isCompact_Icc isOpen_univ (subset_univ _) Real.exp
      (fun y _ => Real.contDiff_exp.contDiffAt) g hg hm
  · intro g hg
    obtain ⟨C, -, hC⟩ := exists_norm_le_mul_weight hg
    have hm : ∀ i, ∀ x ∈ S i, g i x ∈ closedBall (0 : ℂ) C := fun i x hx => by
      simpa using hC i x hx
    refine ⟨hasUniformDerivBounds_comp_of_mem_compact _ univ (isCompact_closedBall 0 C) isOpen_univ (subset_univ _) Complex.exp
      (fun y _ => Complex.contDiff_exp.contDiffAt) g hg hm, fun hgc => ?_⟩
    have hK : IsCompact (closedBall (0 : ℂ) C ∩ {z | c ≤ ‖z‖}) :=
      (isCompact_closedBall 0 C).inter_right (isClosed_le continuous_const continuous_norm)
    have hKU : closedBall (0 : ℂ) C ∩ {z | c ≤ ‖z‖} ⊆ {0}ᶜ := fun y hy h0 => by
      have : c ≤ ‖y‖ := hy.2
      rw [h0, norm_zero] at this; linarith
    have hm' : ∀ i, ∀ x ∈ S i, g i x ∈ closedBall (0 : ℂ) C ∩ {z | c ≤ ‖z‖} := fun i x hx =>
      ⟨hm i x hx, hgc i x hx⟩
    exact ⟨hasUniformDerivBounds_comp_of_mem_compact _ _ hK isOpen_compl_singleton hKU (fun z : ℂ => z⁻¹)
        (fun y hy => contDiffAt_inv ℝ hy) g hg hm',
      hasUniformDerivBounds_comp_of_mem_compact _ _ hK isOpen_compl_singleton hKU (fun z : ℂ => Real.log ‖z‖)
        (fun y hy => (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hy)).comp y (contDiffAt_norm ℝ hy))
        g hg hm'⟩
  · intro g hg hgw hgc
    obtain ⟨C, -, hC⟩ := exists_norm_le_mul_weight hg
    have hK : IsCompact (Icc (min (c - 1) 0) (max C 0)) := isCompact_Icc
    have hKU : Icc (min (c - 1) 0) (max C 0) ⊆ Ioi (-1) := fun y hy => by
      have := hy.1; simp only [mem_Ioi]
      rcases min_cases (c - 1) 0 with h | h <;> linarith [h.1]
    have h0 : (0 : ℝ) ∈ Icc (min (c - 1) 0) (max C 0) := ⟨min_le_right _ _, le_max_right _ _⟩
    have hm : ∀ i, ∀ x ∈ S i, g i x ∈ Icc (min (c - 1) 0) (max C 0) := fun i x hx =>
      ⟨le_trans (min_le_left _ _) (by linarith [hgc i x hx]),
        le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC i x hx)) (le_max_left _ _)⟩
    have := hasUniformDerivBounds_comp_sub_map_zero _ _ hK isOpen_Ioi hKU h0 (fun y : ℝ => Real.log (1 + y))
      (fun y hy => (Real.contDiffAt_log.2 (by simp only [mem_Ioi] at hy; linarith)).comp y
        (contDiffAt_const.add contDiffAt_id)) g hg hgw hm
    simpa using this
  · intro g hg hgw hgc
    obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_weight hg
    have hK : IsCompact (closedBall (0 : ℂ) C ∩ {z | min c 1 ≤ ‖1 + z‖}) :=
      (isCompact_closedBall 0 C).inter_right
        (isClosed_le continuous_const (continuous_norm.comp (continuous_const.add continuous_id)))
    have hU : IsOpen {z : ℂ | 1 + z ≠ 0} := isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
    have hKU : closedBall (0 : ℂ) C ∩ {z | min c 1 ≤ ‖1 + z‖} ⊆ {z : ℂ | 1 + z ≠ 0} := fun y hy h0 => by
      have : min c 1 ≤ ‖1 + y‖ := hy.2
      rw [h0, norm_zero] at this
      rcases min_cases c 1 with h | h <;> linarith [h.1]
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) C ∩ {z | min c 1 ≤ ‖1 + z‖} :=
      ⟨by simpa using hC0, by simp⟩
    have hm : ∀ i, ∀ x ∈ S i, g i x ∈ closedBall (0 : ℂ) C ∩ {z | min c 1 ≤ ‖1 + z‖} := fun i x hx =>
      ⟨by simpa using hC i x hx, le_trans (min_le_left _ _) (hgc i x hx)⟩
    have hd : ∀ y : ℂ, ContDiffAt ℝ ∞ (fun z : ℂ => 1 + z) y := fun y => contDiffAt_const.add contDiffAt_id
    have h1 := hasUniformDerivBounds_comp_sub_map_zero _ _ hK hU hKU h0 (fun z : ℂ => Real.log ‖1 + z‖)
      (fun y hy => by
        have hn : (1 : ℂ) + y ≠ 0 := hy
        exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hn)).comp y ((contDiffAt_norm ℝ hn).comp y (hd y)))
      g hg hgw hm
    have h2 := hasUniformDerivBounds_comp_sub_map_zero _ _ hK hU hKU h0 (fun z : ℂ => (1 + z)⁻¹)
      (fun y hy => (contDiffAt_inv ℝ hy).comp y (hd y)) g hg hgw hm
    exact ⟨by simpa using h1, by simpa using h2⟩
  · intro a h ha0 hh hre
    exact hasUniformDerivBounds_cexp_mul k S c hc a h ha0 hh hre
  · intro a b h ha0 hsm hd hre
    exact hasUniformDerivBounds_cexp a b ha0 h hsm hre k hd

instance instFactUniformDerivBoundsSpecialFunctions [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] : Fact UniformDerivBoundsSpecialFunctions := ⟨uniformDerivBoundsSpecialFunctions_of_closed⟩

end MonopoleEquations
