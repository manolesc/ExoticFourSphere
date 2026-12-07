import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ExistsSphereRadii
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ConnectingTrajectoryCriterion
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexOrderedCriticalValues
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.GradientLikeFlowProduct
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.EmbeddedCompactDomain

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable {S : GradientSlabData I M} {b : ℝ} {p q : M}

omit [FiniteDimensional ℝ E] in
lemma exists_eq_const_of_heightFunction_const {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.vectorField) {t₁ t₂ : ℝ} (ht : t₁ < t₂) {c : ℝ}
    (hconst : ∀ s ∈ Ioo t₁ t₂, S.heightFunction (γ s) = c) : ∃ z, IsCriticalPoint I S.heightFunction z ∧ γ = fun _ => z := by
  have hF := S.contMDiff_heightFunction
  have hderiv : ∀ s, HasDerivAt (S.heightFunction ∘ γ) (tangentDeriv I S.heightFunction (γ s) (S.vectorField (γ s))) s := fun s =>
    hγ.hasDerivAt_comp s (hF.mdifferentiableAt (by simp))
  set s₀ := (t₁ + t₂) / 2 with hs₀
  have hs₀mem : s₀ ∈ Ioo t₁ t₂ := ⟨by rw [hs₀]; linarith, by rw [hs₀]; linarith⟩
  have h0 : tangentDeriv I S.heightFunction (γ s₀) (S.vectorField (γ s₀)) = 0 := by
    have hev : (S.heightFunction ∘ γ) =ᶠ[𝓝 s₀] fun _ => c :=
      eventuallyEq_of_mem (Ioo_mem_nhds hs₀mem.1 hs₀mem.2) fun r hr => hconst r hr
    exact (hderiv s₀).unique (hev.hasDerivAt_iff.2 (hasDerivAt_const s₀ _))
  have hcs : IsCriticalPoint I S.heightFunction (γ s₀) := (S.isGradientLike.directionalDeriv_eq_zero_iff _).1 h0
  exact ⟨γ s₀, hcs, isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := s₀)
    (S.contMDiff_vectorField.of_le (by norm_cast)) hγ (IsolatedCriticalPair.isMIntegralCurve_const_of_isCriticalPoint hcs) rfl⟩

omit [FiniteDimensional ℝ E] in
lemma heightFunction_mem_Ioo_of_connecting (hpq : p ≠ q) {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.vectorField)
    (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) (t : ℝ) : S.heightFunction (γ t) ∈ Ioo (S.heightFunction p) (S.heightFunction q) := by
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
  have hconst_abs : ∀ {t₁ t₂ : ℝ}, t₁ < t₂ → ∀ {c : ℝ}, (∀ s ∈ Ioo t₁ t₂, S.heightFunction (γ s) = c) → False := by
    intro t₁ t₂ ht c hc
    obtain ⟨z, -, hz⟩ := exists_eq_const_of_heightFunction_const hγ ht hc
    rw [hz] at hp hq
    exact hpq ((tendsto_nhds_unique tendsto_const_nhds hp).symm.trans (tendsto_nhds_unique tendsto_const_nhds hq))
  constructor
  · refine lt_of_le_of_ne (hge t) fun heq => hconst_abs (show t - 1 < t by linarith) fun s hs =>
      le_antisymm (heq ▸ hmono hs.2.le) (hge s)
  · refine lt_of_le_of_ne (hle t) fun heq => hconst_abs (show t < t + 1 by linarith) fun s hs =>
      le_antisymm (hle s) (heq ▸ hmono hs.1.le)

theorem exists_mem_unstableSetInLevel_inter_stableSetInLevel (hpm : S.heightFunction p ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin))
    (hqm : S.heightFunction q ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)) (hpb : S.heightFunction p < b) (hbq : b < S.heightFunction q)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ S.vectorField) (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    ∃ t₀, γ t₀ ∈ S.unstableSetInLevel p b ∩ S.stableSetInLevel q b ∧ ∀ s, γ (s + t₀) = S.cutoffFlow s (γ t₀) := by
  have hF := S.contMDiff_heightFunction
  have hpq : p ≠ q := fun h => by rw [h] at hpb; exact lt_asymm hpb hbq
  have hIoo := heightFunction_mem_Ioo_of_connecting hpq hγ hp hq
  have hlimp : Tendsto (S.heightFunction ∘ γ) atBot (𝓝 (S.heightFunction p)) := (hF.continuous.tendsto p).comp hp
  have hlimq : Tendsto (S.heightFunction ∘ γ) atTop (𝓝 (S.heightFunction q)) := (hF.continuous.tendsto q).comp hq
  obtain ⟨t₁, ht₁⟩ := (hlimp.eventually (Iio_mem_nhds hpb)).exists
  obtain ⟨t₂, ht₂⟩ := (hlimq.eventually (Ioi_mem_nhds hbq)).exists
  have hmem : b ∈ uIcc ((S.heightFunction ∘ γ) t₁) ((S.heightFunction ∘ γ) t₂) := Icc_subset_uIcc ⟨ht₁.le, ht₂.le⟩
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_uIcc (hF.continuous.comp hγ.continuous).continuousOn hmem
  have hY : IsMIntegralCurve (γ ∘ (· + t₀)) S.cutoffField := by
    intro s
    have h := hγ.comp_add t₀ s
    have hcut : S.cutoff (S.heightFunction (γ (s + t₀))) = 1 := S.cutoff_eq_one ⟨hpm.1.trans (hIoo _).1.le, (hIoo _).2.le.trans hqm.2⟩
    have : S.cutoffField ((γ ∘ (· + t₀)) s) = S.vectorField ((γ ∘ (· + t₀)) s) := by
      simp only [comp_apply]; rw [S.cutoffField_apply, hcut, one_smul]
    rw [this]; exact h
  have horbit : ∀ s, γ (s + t₀) = S.cutoffFlow s (γ t₀) := fun s => by
    have := eq_flow_of_isMIntegralCurve (hc := S.exists_isMIntegralCurve_cutoffField) S.contMDiff_cutoffField_one hY s
    simpa [GradientSlabData.cutoffFlow] using this
  refine ⟨t₀, ⟨⟨ht₀, ?_⟩, ⟨ht₀, ?_⟩⟩, horbit⟩
  · have : (fun s => S.cutoffFlow s (γ t₀)) = γ ∘ fun s => s + t₀ := funext fun s => (horbit s).symm
    rw [this]; exact hp.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  · have : (fun s => S.cutoffFlow s (γ t₀)) = γ ∘ fun s => s + t₀ := funext fun s => (horbit s).symm
    rw [this]; exact hq.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

end GradientSlabData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
