import MonopoleEquations.ThickenedFiniteIndexSystems.ConcatenatedSystem
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.SystemConcatenation
open MonopoleEquations ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]
variable {𝒢 𝒢₂ : ParametrizedGaugeSystem X Y L L' G} {O : Set X} {R R₂ : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}

theorem concatSystem_exists_subseq_eq_mul_expMap (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) (hO : AgreeNearJunction 𝒢 𝒢₂ O)
    (hr1 : (𝒢.reparametrize timeReparamOntoReal).IsAdmissible) (hr2 : (𝒢₂.reparametrize timeReparamLateRise).IsAdmissible)
    (z : ℕ → ℝ × X) (g : ℕ → G) (z₀ : ℝ × X) (y : X) (hz₀ : z₀ ∈ (concatSystem 𝒢 𝒢₂ O).domain)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hy : Tendsto (fun n => (concatSystem 𝒢 𝒢₂ O).action (z n).1 (g n) (z n).2) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (g₀ : G) (ξ : ℕ → L), StrictMono φ ∧ Tendsto ξ atTop (𝓝 0) ∧
      ∀ n, g (φ n) = g₀ * (concatSystem 𝒢 𝒢₂ O).expMap (ξ n) := by
  have hz1 := (continuous_fst.tendsto z₀).comp hz
  by_cases h : z₀.1 ≤ 1/2
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hz1.eventually (Iio_mem_nhds (show z₀.1 < 3/4 by linarith)))
    have hy' : Tendsto (fun n => (𝒢.reparametrize timeReparamOntoReal).action (z (n + N)).1 (g (n + N)) (z (n + N)).2)
        atTop (𝓝 y) := by
      refine ((tendsto_add_atTop_iff_nat N).2 hy).congr fun n => ?_
      have hN' : (z (n + N)).1 < 3/4 := hN _ (Nat.le_add_left N n)
      show (concatSystem 𝒢 𝒢₂ O).action _ _ _ = 𝒢.action (timeReparamOntoReal _) _ _
      rw [concatSystem_action_of_lt_three_quarters hM hN']
    obtain ⟨φ, g₀, ξ, hφ, hξ, hg⟩ := hr1.exists_subseq_eq_mul_exp_of_tendsto_act (fun n => z (n + N)) (fun n => g (n + N)) z₀ y
      (mem_domain_of_mem_concatSystem_domain_of_le_half hO hz₀ h) ((tendsto_add_atTop_iff_nat N).2 hz) hy'
    exact ⟨fun n => φ n + N, g₀, ξ, fun a b hab => Nat.add_lt_add_right (hφ hab) N, hξ, fun n => hg n⟩
  · have h' : (1:ℝ)/4 < z₀.1 := by linarith [not_le.1 h]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz1.eventually (Ioi_mem_nhds h'))
    have hy' : Tendsto (fun n => (𝒢₂.reparametrize timeReparamLateRise).action (z (n + N)).1 (g (n + N)) (z (n + N)).2)
        atTop (𝓝 y) := by
      refine ((tendsto_add_atTop_iff_nat N).2 hy).congr fun n => ?_
      have hN' : 1/4 < (z (n + N)).1 := hN _ (Nat.le_add_left N n)
      show (concatSystem 𝒢 𝒢₂ O).action _ _ _ = 𝒢₂.action (timeReparamLateRise _) _ _
      rw [concatSystem_action_of_quarter_lt hM hN']
    obtain ⟨φ, g₀, ξ, hφ, hξ, hg⟩ := hr2.exists_subseq_eq_mul_exp_of_tendsto_act (fun n => z (n + N)) (fun n => g (n + N)) z₀ y
      (mem_domain_of_mem_concatSystem_domain_of_half_lt hO hz₀ (not_le.1 h)) ((tendsto_add_atTop_iff_nat N).2 hz) hy'
    refine ⟨fun n => φ n + N, g₀, ξ, fun a b hab => Nat.add_lt_add_right (hφ hab) N, hξ, fun n => ?_⟩
    rw [show g (φ n + N) = g₀ * 𝒢₂.expMap (ξ n) from hg n]
    change g₀ * 𝒢₂.expMap (ξ n) = g₀ * 𝒢.expMap (ξ n)
    rw [hM.expMap_eq]

theorem concatSystem_isAdmissible (hv : 𝒢.IsAdmissible) (hv₂ : 𝒢₂.IsAdmissible) (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) (hO : AgreeNearJunction 𝒢 𝒢₂ O)
    (hr1 : (𝒢.reparametrize timeReparamOntoReal).IsAdmissible) (hr2 : (𝒢₂.reparametrize timeReparamLateRise).IsAdmissible) : (concatSystem 𝒢 𝒢₂ O).IsAdmissible where
  act_one t x := by
    by_cases h : t ≤ 1/2
    · rw [concatSystem_action_of_le_half h]; exact hv.act_one _ _
    · rw [concatSystem_action_of_half_lt (not_le.1 h)]; exact hv₂.act_one _ _
  act_mul t g k x := by
    by_cases h : t ≤ 1/2
    · rw [concatSystem_action_of_le_half h]; exact hv.act_mul _ _ _ _
    · rw [concatSystem_action_of_half_lt (not_le.1 h)]; exact hv₂.act_mul _ _ _ _
  act_sub_act t g x y := by
    by_cases h : t ≤ 1/2
    · rw [concatSystem_action_of_le_half h]; exact hv.act_sub_act _ _ _ _
    · rw [concatSystem_action_of_half_lt (not_le.1 h)]; change _ = 𝒢.configurationAction g (x - y); rw [hM.configurationAction_eq]; exact hv₂.act_sub_act _ _ _ _
  contDiff_act_zero g := by
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    by_cases h : t₀ < 3/4
    · refine (hr1.contDiff_act_zero g).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [concatSystem_action_of_lt_three_quarters hM ht]; rfl
    · refine (hr2.contDiff_act_zero g).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (1/4:ℝ) < t₀ by linarith [not_lt.1 h])] with t ht
      rw [concatSystem_action_of_quarter_lt hM ht]; rfl
  exp_zero := hv.exp_zero
  contDiff_act_exp := by
    refine contDiff_iff_contDiffAt.2 fun z₀ => ?_
    by_cases h : z₀.2.1 < 3/4
    · refine hr1.contDiff_act_exp.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show z₀ ∈ {z : L × ℝ × X | z.2.1 < 3/4} from h)] with z hz
      rw [concatSystem_action_of_lt_three_quarters hM hz]; rfl
    · refine hr2.contDiff_act_exp.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (by fun_prop)).mem_nhds
        (show z₀ ∈ {z : L × ℝ × X | 1/4 < z.2.1} by
          show (1/4:ℝ) < z₀.2.1; linarith [not_lt.1 h])] with z hz
      rw [concatSystem_action_of_quarter_lt hM hz]
      change 𝒢₂.action (timeReparamLateRise z.2.1) (𝒢.expMap z.1) z.2.2 = 𝒢₂.action (timeReparamLateRise z.2.1) (𝒢₂.expMap z.1) z.2.2
      rw [hM.expMap_eq]
  contDiff_equationAction_exp := hv.contDiff_equationAction_exp
  isOpen_domain := by
    have h1 : IsOpen {z : ℝ × X | z.1 < 1/2} := isOpen_lt continuous_fst continuous_const
    have h2 : IsOpen {z : ℝ × X | 1/2 < z.1} := isOpen_lt continuous_const continuous_fst
    exact ((h1.inter hr1.isOpen_domain).union (h2.inter hr2.isOpen_domain)).union (isOpen_Ioo.prod hO.1)
  act_mem_domain t x g hz := by
    rcases mem_concatSystem_domain_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine mem_concatSystem_domain_iff.2 (Or.inl ⟨h1, ?_⟩)
      change (timeReparamOntoReal t, (concatSystem 𝒢 𝒢₂ O).action t g x) ∈ 𝒢.domain
      rw [concatSystem_action_of_le_half (s := t) h1.le]; exact hv.act_mem_domain _ _ _ h2
    · refine mem_concatSystem_domain_iff.2 (Or.inr (Or.inl ⟨h1, ?_⟩))
      change (timeReparamLateRise t, (concatSystem 𝒢 𝒢₂ O).action t g x) ∈ 𝒢₂.domain
      rw [concatSystem_action_of_half_lt (s := t) h1]; exact hv₂.act_mem_domain _ _ _ h2
    · refine mem_concatSystem_domain_iff.2 (Or.inr (Or.inr ⟨h1, ?_⟩))
      change (concatSystem 𝒢 𝒢₂ O).action t g x ∈ O
      rw [concatSystem_action_of_lt_three_quarters (s := t) hM h1.2, timeReparamOntoReal_eq_one h1.1.le]; exact hO.2.1 _ _ h2
  contDiffOn_equation := by
    intro z₀ hz₀
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases h : z₀.1 ≤ 1/2
    · refine (hr1.contDiffOn_equation.contDiffAt (hr1.isOpen_domain.mem_nhds (mem_domain_of_mem_concatSystem_domain_of_le_half hO hz₀ h))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_earlyRegion hO.1).mem_nhds (mem_earlyRegion_of_mem_concatSystem_domain hz₀ h)] with z hz
      exact (concatSystem_fieldEquation_gaugeFixing_of_mem_earlyRegion hO hz).1
    · refine (hr2.contDiffOn_equation.contDiffAt (hr2.isOpen_domain.mem_nhds (mem_domain_of_mem_concatSystem_domain_of_half_lt hO hz₀ (not_le.1 h)))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lateRegion hO.1).mem_nhds (mem_lateRegion_of_half_lt (not_le.1 h))] with z hz
      exact (concatSystem_fieldEquation_gaugeFixing_of_mem_lateRegion hO hz).1
  equation_act t x g hz := by
    by_cases h : t ≤ 1/2
    · rw [concatSystem_fieldEquation_of_le_half h, concatSystem_action_of_le_half h]; exact hv.equation_act _ _ _ (mem_domain_of_mem_concatSystem_domain_of_le_half (z := (t, x)) hO hz h)
    · rw [concatSystem_fieldEquation_of_half_lt (not_le.1 h), concatSystem_action_of_half_lt (not_le.1 h)]; change _ = 𝒢.equationAction g _; rw [hM.equationAction_eq]
      exact hv₂.equation_act _ _ _ (mem_domain_of_mem_concatSystem_domain_of_half_lt (z := (t, x)) hO hz (not_le.1 h))
  continuousOn_gaugeFixing := by
    intro z₀ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : z₀.1 ≤ 1/2
    · refine (hr1.continuousOn_gaugeFixing.continuousAt (hr1.isOpen_domain.mem_nhds (mem_domain_of_mem_concatSystem_domain_of_le_half hO hz₀ h))).congr ?_
      filter_upwards [(isOpen_earlyRegion hO.1).mem_nhds (mem_earlyRegion_of_mem_concatSystem_domain hz₀ h)] with z hz
      exact (concatSystem_fieldEquation_gaugeFixing_of_mem_earlyRegion hO hz).2.symm
    · refine (hr2.continuousOn_gaugeFixing.continuousAt (hr2.isOpen_domain.mem_nhds (mem_domain_of_mem_concatSystem_domain_of_half_lt hO hz₀ (not_le.1 h)))).congr ?_
      filter_upwards [(isOpen_lateRegion hO.1).mem_nhds (mem_lateRegion_of_half_lt (not_le.1 h))] with z hz
      exact (concatSystem_fieldEquation_gaugeFixing_of_mem_lateRegion hO hz).2.symm
  gaugeFixing_act t x g v hz := by
    by_cases h : t ≤ 1/2
    · rw [concatSystem_gaugeFixing_of_le_half h, concatSystem_action_of_le_half h]; exact hv.gaugeFixing_act _ _ _ _ (mem_domain_of_mem_concatSystem_domain_of_le_half (z := (t, x)) hO hz h)
    · rw [concatSystem_gaugeFixing_of_half_lt (not_le.1 h), concatSystem_action_of_half_lt (not_le.1 h)]
      change 𝒢₂.gaugeFixing _ _ (𝒢.configurationAction g v) = 𝒢.gaugeFixingAction g _; rw [hM.configurationAction_eq, hM.gaugeFixingAction_eq]
      exact hv₂.gaugeFixing_act _ _ _ _ (mem_domain_of_mem_concatSystem_domain_of_half_lt (z := (t, x)) hO hz (not_le.1 h))
  isInvertible_gaugeFixing_comp_infinitesimalAction t x hz := by
    by_cases h : t ≤ 1/2
    · rw [concatSystem_gaugeFixing_of_le_half h, concatSystem_infinitesimalAction_of_le_half x h]; exact hv.isInvertible_gaugeFixing_comp_infinitesimalAction _ _ (mem_domain_of_mem_concatSystem_domain_of_le_half (z := (t, x)) hO hz h)
    · rw [concatSystem_gaugeFixing_of_half_lt (not_le.1 h), concatSystem_infinitesimalAction_of_half_lt hM x (not_le.1 h)]
      exact hv₂.isInvertible_gaugeFixing_comp_infinitesimalAction _ _ (mem_domain_of_mem_concatSystem_domain_of_half_lt (z := (t, x)) hO hz (not_le.1 h))
  isFiniteIndex_deformationOperator t x hz := by
    by_cases h : t ≤ 1/2
    · rw [concatSystem_deformationOperator_of_le_half x h]; exact hv.isFiniteIndex_deformationOperator _ _ (mem_domain_of_mem_concatSystem_domain_of_le_half (z := (t, x)) hO hz h)
    · rw [concatSystem_deformationOperator_of_half_lt x (not_le.1 h)]; exact hv₂.isFiniteIndex_deformationOperator _ _ (mem_domain_of_mem_concatSystem_domain_of_half_lt (z := (t, x)) hO hz (not_le.1 h))
  actsTrivially_of_act_eq_self t x g hz heq := by
    by_cases h : t ≤ 1/2
    · rw [concatSystem_action_of_le_half h] at heq
      exact (concatSystem_actsTrivially_iff hM g).2 (hv.actsTrivially_of_act_eq_self _ _ _ (mem_domain_of_mem_concatSystem_domain_of_le_half (z := (t, x)) hO hz h) heq)
    · rw [concatSystem_action_of_half_lt (not_le.1 h)] at heq
      exact (concatSystem_actsTrivially_iff hM g).2 ((hM.actsTrivially_iff g).2 (hv₂.actsTrivially_of_act_eq_self _ _ _ (mem_domain_of_mem_concatSystem_domain_of_half_lt (z := (t, x)) hO hz (not_le.1 h)) heq))
  exists_subseq_eq_mul_exp_of_tendsto_act := concatSystem_exists_subseq_eq_mul_expMap hM hO hr1 hr2

end MonopoleEquations.SystemConcatenation
