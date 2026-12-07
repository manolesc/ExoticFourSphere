import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IsolatedCriticalPair

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData.IsolatedCriticalPair

variable {S : GradientSlabData I M} {b : ℝ} {p q : M} (T : S.IsolatedCriticalPair p q b)
include T

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] T in
lemma isMIntegralCurve_const_of_isCriticalPoint {c : M} (hc : IsCriticalPoint I S.heightFunction c) : IsMIntegralCurve (fun _ : ℝ => c) S.vectorField := by
  intro s
  have h := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) c s
  rwa [S.isGradientLike.eq_zero_of_isCriticalPoint hc, ContinuousLinearMap.smulRight_zero]

omit [FiniteDimensional ℝ E] in
lemma eq_const_of_heightFunction_eq {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.vectorField) {c : M} (hcp : c = p ∨ c = q)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) (hconst : ∀ s ∈ Ioo t₁ t₂, S.heightFunction (γ s) = S.heightFunction c) : γ = fun _ => c := by
  have hF := S.contMDiff_heightFunction
  have hderiv : ∀ s, HasDerivAt (S.heightFunction ∘ γ) (tangentDeriv I S.heightFunction (γ s) (S.vectorField (γ s))) s := fun s =>
    hγ.hasDerivAt_comp s (hF.mdifferentiableAt (by simp))
  have hcc : IsCriticalPoint I S.heightFunction c := by rcases hcp with rfl | rfl; exacts [T.isCriticalPoint_lower, T.isCriticalPoint_upper]
  have hcw : S.heightFunction c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := by rcases hcp with rfl | rfl; exacts [T.heightFunction_lowerCriticalPoint_mem_Ioo, T.heightFunction_upperCriticalPoint_mem_Ioo]
  set s₀ := (t₁ + t₂) / 2 with hs₀
  have hs₀mem : s₀ ∈ Ioo t₁ t₂ := ⟨by rw [hs₀]; linarith, by rw [hs₀]; linarith⟩
  have h0 : tangentDeriv I S.heightFunction (γ s₀) (S.vectorField (γ s₀)) = 0 := by
    have hev : (S.heightFunction ∘ γ) =ᶠ[𝓝 s₀] fun _ => S.heightFunction c :=
      eventuallyEq_of_mem (Ioo_mem_nhds hs₀mem.1 hs₀mem.2) fun r hr => hconst r hr
    exact (hderiv s₀).unique (hev.hasDerivAt_iff.2 (hasDerivAt_const s₀ _))
  have hcs : IsCriticalPoint I S.heightFunction (γ s₀) := (S.isGradientLike.directionalDeriv_eq_zero_iff _).1 h0
  have hγs₀ : γ s₀ = c := by
    have hval : S.heightFunction (γ s₀) = S.heightFunction c := hconst s₀ hs₀mem
    rcases T.eq_or_eq_of_isCriticalPoint _ hcs (hval ▸ hcw) with h | h <;> rcases hcp with rfl | rfl
    · exact h
    · rw [h] at hval; exact absurd hval T.heightFunction_lowerCriticalPoint_ne_upper
    · rw [h] at hval; exact absurd hval.symm T.heightFunction_lowerCriticalPoint_ne_upper
    · exact h
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := s₀)
    (S.contMDiff_vectorField.of_le (by norm_cast)) hγ (isMIntegralCurve_const_of_isCriticalPoint hcc) hγs₀

omit [FiniteDimensional ℝ E] in
lemma heightFunction_mem_Ioo_of_connecting {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.vectorField) (hp : Tendsto γ atBot (𝓝 p))
    (hq : Tendsto γ atTop (𝓝 q)) (t : ℝ) : S.heightFunction (γ t) ∈ Ioo (S.heightFunction p) (S.heightFunction q) := by
  have hF := S.contMDiff_heightFunction
  have hderiv : ∀ s, HasDerivAt (S.heightFunction ∘ γ) (tangentDeriv I S.heightFunction (γ s) (S.vectorField (γ s))) s := fun s =>
    hγ.hasDerivAt_comp s (hF.mdifferentiableAt (by simp))
  have hmono : Monotone (S.heightFunction ∘ γ) :=
    monotone_of_deriv_nonneg (fun s => (hderiv s).differentiableAt) fun s => by
      rw [(hderiv s).deriv]; exact S.isGradientLike.directionalDeriv_nonneg _
  have hlimp : Tendsto (S.heightFunction ∘ γ) atBot (𝓝 (S.heightFunction p)) := (hF.continuous.tendsto p).comp hp
  have hlimq : Tendsto (S.heightFunction ∘ γ) atTop (𝓝 (S.heightFunction q)) := (hF.continuous.tendsto q).comp hq
  have hge : ∀ s, S.heightFunction p ≤ S.heightFunction (γ s) := fun s => hmono.le_of_tendsto hlimp s
  have hle : ∀ s, S.heightFunction (γ s) ≤ S.heightFunction q := fun s => hmono.ge_of_tendsto hlimq s
  have hpq := T.lowerCriticalPoint_ne_upperCriticalPoint
  constructor
  · refine lt_of_le_of_ne (hge t) fun heq => ?_
    have hconst : ∀ s ∈ Ioo (t - 1) t, S.heightFunction (γ s) = S.heightFunction p := fun s hs =>
      le_antisymm (heq ▸ hmono hs.2.le) (hge s)
    have := T.eq_const_of_heightFunction_eq hγ (Or.inl rfl) (by linarith) hconst
    rw [this] at hq
    exact hpq (tendsto_nhds_unique tendsto_const_nhds hq)
  · refine lt_of_le_of_ne (hle t) fun heq => ?_
    have hconst : ∀ s ∈ Ioo t (t + 1), S.heightFunction (γ s) = S.heightFunction q := fun s hs =>
      le_antisymm (hle s) (heq ▸ hmono hs.1.le)
    have := T.eq_const_of_heightFunction_eq hγ (Or.inr rfl) (by linarith) hconst
    rw [this] at hp
    exact hpq (tendsto_nhds_unique hp tendsto_const_nhds)

theorem exists_mem_levelSetFlowAbove_inter_levelSetFlowBelow {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.vectorField)
    (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    ∃ t₀, γ t₀ ∈ S.levelSetFlowAbove b (S.heightFunction p) ∩ S.levelSetFlowBelow b (S.heightFunction q) := by
  have hF := S.contMDiff_heightFunction
  have hIoo := T.heightFunction_mem_Ioo_of_connecting hγ hp hq
  have hlimp : Tendsto (S.heightFunction ∘ γ) atBot (𝓝 (S.heightFunction p)) := (hF.continuous.tendsto p).comp hp
  have hlimq : Tendsto (S.heightFunction ∘ γ) atTop (𝓝 (S.heightFunction q)) := (hF.continuous.tendsto q).comp hq
  obtain ⟨t₁, ht₁⟩ := (hlimp.eventually (Iio_mem_nhds T.lower_lt_level)).exists
  obtain ⟨t₂, ht₂⟩ := (hlimq.eventually (Ioi_mem_nhds T.level_lt_upper)).exists
  have hmem : b ∈ uIcc ((S.heightFunction ∘ γ) t₁) ((S.heightFunction ∘ γ) t₂) := Icc_subset_uIcc ⟨ht₁.le, ht₂.le⟩
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_uIcc (hF.continuous.comp hγ.continuous).continuousOn hmem
  refine ⟨t₀, ?_⟩
  have hY : IsMIntegralCurve (γ ∘ (· + t₀)) S.cutoffField := by
    intro s
    have h := hγ.comp_add t₀ s
    have hcut : S.cutoff (S.heightFunction (γ (s + t₀))) = 1 :=
      S.cutoff_eq_one ⟨T.lower_mem_innerWindow.1.le.trans (hIoo _).1.le, (hIoo _).2.le.trans T.upper_mem_innerWindow.2.le⟩
    have : S.cutoffField ((γ ∘ (· + t₀)) s) = S.vectorField ((γ ∘ (· + t₀)) s) := by
      simp only [comp_apply]; rw [S.cutoffField_apply, hcut, one_smul]
    rw [this]; exact h
  have horbit : ∀ s, γ (s + t₀) = S.cutoffFlow s (γ t₀) := fun s => by
    have := eq_flow_of_isMIntegralCurve (hc := S.exists_isMIntegralCurve_cutoffField) S.contMDiff_cutoffField_one hY s
    simpa [GradientSlabData.cutoffFlow] using this
  refine ⟨⟨ht₀, fun s => ?_⟩, ⟨ht₀, fun s => ?_⟩⟩
  · rw [← horbit]; exact (hIoo _).1.le
  · rw [← horbit]; exact (hIoo _).2.le

theorem noConnectingTrajectory_iff_disjoint [SigmaCompactSpace M] :
    NoConnectingTrajectory S.vectorField p q ↔ Disjoint (S.levelSetFlowAbove b (S.heightFunction p)) (S.levelSetFlowBelow b (S.heightFunction q)) := by
  refine ⟨T.disjoint_levelSetFlowAbove_levelSetFlowBelow, fun hdisj => ?_⟩
  rintro ⟨γ, hγ, hp, hq⟩
  obtain ⟨t₀, h₁, h₂⟩ := T.exists_mem_levelSetFlowAbove_inter_levelSetFlowBelow hγ hp hq
  exact Set.disjoint_left.1 hdisj h₁ h₂

end GradientSlabData.IsolatedCriticalPair

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
