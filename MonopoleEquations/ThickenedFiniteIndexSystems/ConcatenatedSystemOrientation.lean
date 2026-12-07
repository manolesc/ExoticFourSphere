import MonopoleEquations.ThickenedFiniteIndexSystems.ConcatenatedSystemAdmissible
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.SystemConcatenation
open MonopoleEquations ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]
variable {𝒢 𝒢₂ : ParametrizedGaugeSystem X Y L L' G} {O : Set X} {R R₂ : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}

theorem exists_bound_of_bound_shift (a b : ℕ → ℝ) (N : ℕ) (C' : ℝ) (h : ∀ n, a (n + N) ≤ C' ∧ b (n + N) ≤ C')
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) : ∃ C'', ∀ n, a n ≤ C'' ∧ b n ≤ C'' := by
  have hC' : 0 ≤ C' := le_trans (ha _) (h 0).1
  have hs : 0 ≤ ∑ n ∈ Finset.range N, (a n + b n) :=
    Finset.sum_nonneg fun n _ => add_nonneg (ha n) (hb n)
  refine ⟨C' + ∑ n ∈ Finset.range N, (a n + b n), fun n => ?_⟩
  by_cases hn : n < N
  · have := Finset.single_le_sum (f := fun n => a n + b n) (fun n _ => add_nonneg (ha n) (hb n))
      (Finset.mem_range.2 hn)
    constructor <;> linarith [ha n, hb n]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
    constructor <;> linarith [(h k).1, (h k).2]

theorem concatSystem_admitsCutoffPerturbation (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) (hO : AgreeNearJunction 𝒢 𝒢₂ O) (ha : 𝒢.AdmitsCutoffPerturbation)
    (ha1 : (𝒢.reparametrize timeReparamOntoReal).AdmitsCutoffPerturbation) (ha2 : (𝒢₂.reparametrize timeReparamLateRise).AdmitsCutoffPerturbation) : (concatSystem 𝒢 𝒢₂ O).AdmitsCutoffPerturbation where
  hasSmoothBumpFunction := ha.hasSmoothBumpFunction
  isFiniteRankLimit_fderiv_equationAction := ha.isFiniteRankLimit_fderiv_equationAction
  exists_norm_equationAction_le := by
    intro z g z₀ C hz₀ hz hC
    have hz1 := (continuous_fst.tendsto z₀).comp hz
    have key : ∃ N C', ∀ n, ‖(𝒢.equationAction (g (n + N))⁻¹ : Y →L[ℝ] Y)‖ ≤ C' ∧
        ‖(𝒢.equationAction (g (n + N)) : Y →L[ℝ] Y)‖ ≤ C' := by
      by_cases h : z₀.1 ≤ 1/2
      · obtain ⟨N, hN⟩ := eventually_atTop.1 (hz1.eventually (Iio_mem_nhds (show z₀.1 < 3/4 by linarith)))
        refine ⟨N, ha1.exists_norm_equationAction_le (fun n => z (n + N)) (fun n => g (n + N)) z₀ C (mem_domain_of_mem_concatSystem_domain_of_le_half hO hz₀ h)
          ((tendsto_add_atTop_iff_nat N).2 hz) fun n => ?_⟩
        have hN' : (z (n + N)).1 < 3/4 := hN _ (Nat.le_add_left N n)
        have := hC (n + N)
        rw [concatSystem_action_of_lt_three_quarters hM hN'] at this
        exact this
      · have h' : (1:ℝ)/4 < z₀.1 := by linarith [not_le.1 h]
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hz1.eventually (Ioi_mem_nhds h'))
        obtain ⟨C', hC'⟩ := ha2.exists_norm_equationAction_le (fun n => z (n + N)) (fun n => g (n + N)) z₀ C
          (mem_domain_of_mem_concatSystem_domain_of_half_lt hO hz₀ (not_le.1 h)) ((tendsto_add_atTop_iff_nat N).2 hz) fun n => by
            have hN' : 1/4 < (z (n + N)).1 := hN _ (Nat.le_add_left N n)
            have := hC (n + N)
            rw [concatSystem_action_of_quarter_lt hM hN'] at this
            exact this
        refine ⟨N, C', fun n => ?_⟩
        have := hC' n
        change ‖(𝒢₂.equationAction (g (n + N))⁻¹ : Y →L[ℝ] Y)‖ ≤ C' ∧ ‖(𝒢₂.equationAction (g (n + N)) : Y →L[ℝ] Y)‖ ≤ C' at this
        rw [← hM.equationAction_eq] at this
        exact this
    obtain ⟨N, C', hC'⟩ := key
    exact exists_bound_of_bound_shift (fun n => ‖(𝒢.equationAction (g n)⁻¹ : Y →L[ℝ] Y)‖) (fun n => ‖(𝒢.equationAction (g n) : Y →L[ℝ] Y)‖)
      N C' hC' (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

theorem concatSystem_invariantOrientation (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) (hO : AgreeNearJunction 𝒢 𝒢₂ O) (ho : 𝒢.InvariantOrientation 0 R) (ho₂ : 𝒢₂.InvariantOrientation 0 R₂)
    (hr1 : (𝒢.reparametrize timeReparamOntoReal).IsAdmissible) (hr2 : (𝒢₂.reparametrize timeReparamLateRise).IsAdmissible)
    (ho1 : (𝒢.reparametrize timeReparamOntoReal).InvariantOrientation 0 fun s => R (timeReparamOntoReal s)) (ho2 : (𝒢₂.reparametrize timeReparamLateRise).InvariantOrientation 0 fun s => R₂ (timeReparamLateRise s)) :
    (concatSystem 𝒢 𝒢₂ O).InvariantOrientation 0 (concatOrientation R R₂) where
  continuousOn := by
    rintro _ ⟨z, hz, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h : z.1 ≤ 1/2
    · have hm : z.1 ∈ Prod.fst '' (𝒢.reparametrize timeReparamOntoReal).domain := ⟨z, mem_domain_of_mem_concatSystem_domain_of_le_half hO hz h, rfl⟩
      refine (ho1.continuousOn.continuousAt ((isOpenMap_fst _ hr1.isOpen_domain).mem_nhds hm)).congr ?_
      filter_upwards [Iio_mem_nhds (show z.1 < 3/4 by linarith)] with s hs
      exact (concatOrientation_of_lt_three_quarters hM hs).symm
    · have hm : z.1 ∈ Prod.fst '' (𝒢₂.reparametrize timeReparamLateRise).domain := ⟨z, mem_domain_of_mem_concatSystem_domain_of_half_lt hO hz (not_le.1 h), rfl⟩
      refine (ho2.continuousOn.continuousAt ((isOpenMap_fst _ hr2.isOpen_domain).mem_nhds hm)).congr ?_
      filter_upwards [Ioi_mem_nhds (show (1:ℝ)/4 < z.1 by linarith [not_le.1 h])] with s hs
      exact (concatOrientation_of_quarter_lt hM hs).symm
  isInvertible_and_isFiniteRankLimit_sub t x hz := by
    by_cases h : t ≤ 1/2
    · rw [concatOrientation_of_le_half h, concatSystem_deformationOperator_of_le_half x h]; exact ho.isInvertible_and_isFiniteRankLimit_sub _ _ (mem_domain_of_mem_concatSystem_domain_of_le_half (z := (t, x)) hO hz h)
    · rw [concatOrientation_of_half_lt (not_le.1 h), concatSystem_deformationOperator_of_half_lt x (not_le.1 h)]
      exact ho₂.isInvertible_and_isFiniteRankLimit_sub _ _ (mem_domain_of_mem_concatSystem_domain_of_half_lt (z := (t, x)) hO hz (not_le.1 h))
  relativeSign_conjugate_eq_one t x g hz := by
    by_cases h : t ≤ 1/2
    · rw [concatOrientation_of_le_half h]; exact ho.relativeSign_conjugate_eq_one _ _ g (mem_domain_of_mem_concatSystem_domain_of_le_half (z := (t, x)) hO hz h)
    · rw [concatOrientation_of_half_lt (not_le.1 h)]
      have e1 : (concatSystem 𝒢 𝒢₂ O).configurationAction = 𝒢₂.configurationAction := hM.configurationAction_eq
      have e2 : (concatSystem 𝒢 𝒢₂ O).equationAction = 𝒢₂.equationAction := hM.equationAction_eq
      have e3 : (concatSystem 𝒢 𝒢₂ O).gaugeFixingAction = 𝒢₂.gaugeFixingAction := hM.gaugeFixingAction_eq
      rw [e1, e2, e3]
      exact ho₂.relativeSign_conjugate_eq_one _ _ g (mem_domain_of_mem_concatSystem_domain_of_half_lt (z := (t, x)) hO hz (not_le.1 h))

theorem hasSameGermAlongZeros_concatSystem_zero (hv : 𝒢.IsAdmissible) (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) (hO : AgreeNearJunction 𝒢 𝒢₂ O) :
    𝒢.HasSameGermAlongZeros R 0 (concatSystem 𝒢 𝒢₂ O) (concatOrientation R R₂) 0 where
  action_eq := by rw [concatSystem_action_of_le_half (by norm_num : (0:ℝ) ≤ 1/2), timeReparamOntoReal_zero]
  configurationAction_eq := rfl
  equationAction_eq := rfl
  gaugeFixingAction_eq := rfl
  expMap_eq := rfl
  actsTrivially_iff g := (concatSystem_actsTrivially_iff hM g).symm
  orientation_eq := by rw [concatOrientation_of_le_half (by norm_num : (0:ℝ) ≤ 1/2), timeReparamOntoReal_zero]
  exists_isOpen_invariant_germ_eq := by
    refine ⟨{x | ((0:ℝ), x) ∈ 𝒢.domain}, hv.isOpen_domain.preimage (by fun_prop), fun x g hx => hv.act_mem_domain _ _ _ hx,
      fun x hx => ⟨hx, ?_, ?_, ?_⟩, fun x hx => hx.1, fun x hx => ?_⟩
    · refine mem_concatSystem_domain_iff.2 (Or.inl ⟨by norm_num, ?_⟩)
      show (timeReparamOntoReal 0, x) ∈ 𝒢.domain
      rw [timeReparamOntoReal_zero]; exact hx
    · rw [concatSystem_fieldEquation_of_le_half (by norm_num : (0:ℝ) ≤ 1/2), timeReparamOntoReal_zero]
    · rw [concatSystem_gaugeFixing_of_le_half (by norm_num : (0:ℝ) ≤ 1/2), timeReparamOntoReal_zero]
    · have := mem_domain_of_mem_concatSystem_domain_of_le_half hO hx.1 (by norm_num)
      show ((0:ℝ), x) ∈ 𝒢.domain
      rw [← timeReparamOntoReal_zero]; exact this

theorem hasSameGermAlongZeros_concatSystem_one (hv₂ : 𝒢₂.IsAdmissible) (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) (hO : AgreeNearJunction 𝒢 𝒢₂ O) :
    𝒢₂.HasSameGermAlongZeros R₂ 1 (concatSystem 𝒢 𝒢₂ O) (concatOrientation R R₂) 1 where
  action_eq := by rw [concatSystem_action_of_half_lt (by norm_num : (1/2:ℝ) < 1), timeReparamLateRise_one]
  configurationAction_eq := hM.configurationAction_eq.symm
  equationAction_eq := hM.equationAction_eq.symm
  gaugeFixingAction_eq := hM.gaugeFixingAction_eq.symm
  expMap_eq := hM.expMap_eq.symm
  actsTrivially_iff g := (hM.actsTrivially_iff g).symm.trans (concatSystem_actsTrivially_iff hM g).symm
  orientation_eq := by rw [concatOrientation_of_half_lt (by norm_num : (1/2:ℝ) < 1), timeReparamLateRise_one]
  exists_isOpen_invariant_germ_eq := by
    refine ⟨{x | ((1:ℝ), x) ∈ 𝒢₂.domain}, hv₂.isOpen_domain.preimage (by fun_prop), fun x g hx => hv₂.act_mem_domain _ _ _ hx,
      fun x hx => ⟨hx, ?_, ?_, ?_⟩, fun x hx => hx.1, fun x hx => ?_⟩
    · refine mem_concatSystem_domain_iff.2 (Or.inr (Or.inl ⟨by norm_num, ?_⟩))
      show (timeReparamLateRise 1, x) ∈ 𝒢₂.domain
      rw [timeReparamLateRise_one]; exact hx
    · rw [concatSystem_fieldEquation_of_half_lt (by norm_num : (1/2:ℝ) < 1), timeReparamLateRise_one]
    · rw [concatSystem_gaugeFixing_of_half_lt (by norm_num : (1/2:ℝ) < 1), timeReparamLateRise_one]
    · have := mem_domain_of_mem_concatSystem_domain_of_half_lt hO hx.1 (by norm_num)
      show ((1:ℝ), x) ∈ 𝒢₂.domain
      rw [← timeReparamLateRise_one]; exact this

end MonopoleEquations.SystemConcatenation
