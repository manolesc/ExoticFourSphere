import MonopoleEquations.ConnectionsAndCurvature.TopologicalChargeStatements
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace PathConcatenation

def concatReparam (τ : ℝ) : ℝ := Real.smoothTransition (3 * τ) + Real.smoothTransition (3 * τ - 2)

theorem contDiff_concatReparam : ContDiff ℝ ∞ concatReparam := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (h.comp (contDiff_const.mul contDiff_id)).add
    (h.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem concatReparam_mem_Icc (τ : ℝ) : concatReparam τ ∈ Set.Icc (0 : ℝ) 2 := by
  have h1 := Real.smoothTransition.nonneg (3 * τ)
  have h2 := Real.smoothTransition.nonneg (3 * τ - 2)
  have h3 := Real.smoothTransition.le_one (3 * τ)
  have h4 := Real.smoothTransition.le_one (3 * τ - 2)
  unfold concatReparam; constructor <;> linarith

theorem concatReparam_of_nonpos (τ : ℝ) (h : τ ≤ 0) : concatReparam τ = 0 := by
  unfold concatReparam
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num

theorem concatReparam_of_one_le (τ : ℝ) (h : 1 ≤ τ) : concatReparam τ = 2 := by
  unfold concatReparam
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]; norm_num

theorem monotone_concatReparam : Monotone concatReparam := by
  intro x y hxy
  unfold concatReparam
  have h1 := Real.smoothTransition.monotone (show 3 * x ≤ 3 * y by linarith)
  have h2 := Real.smoothTransition.monotone (show 3 * x - 2 ≤ 3 * y - 2 by linarith)
  linarith

theorem concatReparam_eq_one_of_mem_Icc (τ : ℝ) (h : τ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) : concatReparam τ = 1 := by
  obtain ⟨h1, h2⟩ := h
  unfold concatReparam
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem isSmoothFamily_comp_contDiff (N : ℝ → CompatibleMetric B) (hN : CompatibleMetric.IsSmoothFamily N) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    CompatibleMetric.IsSmoothFamily (fun τ => N (c τ)) := by
  intro a
  have hm : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace => (c z.1, z.2)) :=
    (hc.comp contDiff_fst).prodMk contDiff_snd
  have := (hN a).comp hm.contDiffOn (s := Set.univ ×ˢ 𝒜.chartTarget a)
    (fun z hz => ⟨Set.mem_univ _, hz.2⟩)
  exact this

def concatPath (N N' : ℝ → CompatibleMetric B) (τ : ℝ) : CompatibleMetric B := if τ ≤ 1 / 2 then N (concatReparam τ) else N' (concatReparam τ - 1)

theorem isSmoothFamily_concatPath (N N' : ℝ → CompatibleMetric B) (hN : CompatibleMetric.IsSmoothFamily N) (hN' : CompatibleMetric.IsSmoothFamily N')
    (hE : 𝒜.EqOnTargets (N 1).frame (N' 0).frame) : CompatibleMetric.IsSmoothFamily (concatPath N N') := by
  intro a
  have g1 := isSmoothFamily_comp_contDiff N hN concatReparam contDiff_concatReparam a
  have g2 := isSmoothFamily_comp_contDiff N' hN' (fun τ => concatReparam τ - 1) (contDiff_concatReparam.sub contDiff_const) a
  apply contDiffOn_of_locally_contDiffOn
  intro x _
  by_cases hx : x.1 < 2 / 3
  · refine ⟨{z | z.1 < 2 / 3}, isOpen_lt continuous_fst continuous_const, hx, ?_⟩
    refine (g1.mono Set.inter_subset_left).congr ?_
    intro z hz
    obtain ⟨⟨_, hzU⟩, hz2⟩ := hz
    simp only [Set.mem_ofPred_eq] at hz2
    show (concatPath N N' z.1).frame a z.2 = (N (concatReparam z.1)).frame a z.2
    unfold concatPath
    split_ifs with h
    · rfl
    · have hb : concatReparam z.1 = 1 := concatReparam_eq_one_of_mem_Icc _ ⟨by linarith, hz2.le⟩
      rw [hb, sub_self]
      exact (hE a hzU).symm
  · refine ⟨{z | 1 / 3 < z.1}, isOpen_lt continuous_const continuous_fst,
      show 1 / 3 < x.1 by linarith, ?_⟩
    refine (g2.mono Set.inter_subset_left).congr ?_
    intro z hz
    obtain ⟨⟨_, hzU⟩, hz2⟩ := hz
    simp only [Set.mem_ofPred_eq] at hz2
    show (concatPath N N' z.1).frame a z.2 = (N' (concatReparam z.1 - 1)).frame a z.2
    unfold concatPath
    split_ifs with h
    · have hb : concatReparam z.1 = 1 := concatReparam_eq_one_of_mem_Icc _ ⟨hz2.le, by linarith⟩
      rw [hb, sub_self]
      exact hE a hzU
    · rfl

theorem exists_isSmoothFamily_concat (N N' : ℝ → CompatibleMetric B) (hN : CompatibleMetric.IsSmoothFamily N) (hN' : CompatibleMetric.IsSmoothFamily N')
    (hE : 𝒜.EqOnTargets (N 1).frame (N' 0).frame) : ∃ (L : ℝ → CompatibleMetric B) (β : ℝ → ℝ), CompatibleMetric.IsSmoothFamily L ∧
    ContDiff ℝ ∞ β ∧ (∀ τ, β τ ∈ Set.Icc (0 : ℝ) 2) ∧ (∀ τ, τ ≤ 0 → β τ = 0) ∧
    (∀ τ, 1 ≤ τ → β τ = 2) ∧ Monotone β ∧ (∀ τ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), β τ = 1) ∧
    (∀ τ, τ ≤ 1 / 2 → L τ = N (β τ)) ∧ ∀ τ, 1 / 2 < τ → L τ = N' (β τ - 1) :=
  ⟨concatPath N N', concatReparam, isSmoothFamily_concatPath N N' hN hN' hE, contDiff_concatReparam, concatReparam_mem_Icc, concatReparam_of_nonpos, concatReparam_of_one_le, monotone_concatReparam, concatReparam_eq_one_of_mem_Icc,
    fun _ h => if_pos h, fun _ h => if_neg (not_le.mpr h)⟩

end PathConcatenation

theorem existsSmoothFamilyConcat : ExistsSmoothFamilyConcat := by
  unfold ExistsSmoothFamilyConcat
  intros
  apply PathConcatenation.exists_isSmoothFamily_concat <;> assumption

instance instFactExistsSmoothFamilyConcat : Fact ExistsSmoothFamilyConcat := ⟨existsSmoothFamilyConcat⟩

end MonopoleEquations
