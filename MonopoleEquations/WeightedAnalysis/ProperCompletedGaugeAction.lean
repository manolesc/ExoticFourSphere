import MonopoleEquations.WeightedAnalysis.SliceCompletion
import MonopoleEquations.WeightedAnalysis.EventuallyBoundedSequence
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace ProperGaugeAction

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [hE : Fact ContinuousExtensionProperties]
include hE

lemma norm_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1 u

lemma denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

lemma inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

lemma inclusion_self (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.2.2.2.1

lemma continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

lemma bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

lemma inclusion_inclusion (σ : InnerProductScale S) {j l k : ℕ} (h1 : l ≤ j) (h2 : k ≤ l) (w : σ.CompletedLevel j) :
    σ.inclusion l k (σ.inclusion j l w) = σ.inclusion j k w := by
  refine (denseRange_toCompletedLevel σ j).induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [inclusion_toCompletedLevel σ h1, inclusion_toCompletedLevel σ h2, inclusion_toCompletedLevel σ (h2.trans h1)]

lemma exists_norm_le_continuousExtension_add_inclusion (σ : InnerProductScale S) (σ' : InnerProductScale S') (k : ℕ) (P : S →ₗ[ℝ] S') (hb : σ.IsBoundedLinear σ' (k + 1) k P)
    (h : ∃ C, ∀ g, σ.levelNorm (k + 1) g ≤ C * (σ'.levelNorm k (P g) + σ.levelNorm k g)) :
    ∃ C, 0 ≤ C ∧ ∀ x : σ.CompletedLevel (k + 1),
      ‖x‖ ≤ C * (‖σ.continuousExtension σ' (k + 1) k P x‖ + ‖σ.inclusion (k + 1) k x‖) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, fun x => ?_⟩
  refine (denseRange_toCompletedLevel σ (k + 1)).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
  have h0 : 0 ≤ ‖σ'.toCompletedLevel k (P u)‖ + ‖σ.toCompletedLevel k u‖ := by positivity
  rw [continuousExtension_toCompletedLevel σ σ' P hb, inclusion_toCompletedLevel σ (Nat.le_succ k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C) h0)
  rw [norm_toCompletedLevel, norm_toCompletedLevel, norm_toCompletedLevel]
  exact hC u
end

variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [Fact ContinuousExtensionProperties] {𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST}

def completedAction (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) (k : ℕ) (t : ℝ) (a : 𝒮.algebraScale.CompletedLevel (k + 2)) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.configScale.CompletedLevel (k + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction a x +
    𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.inhomogeneousTerm (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) a) a

lemma completedAction_toCompletedLevel (hV : 𝒮.IsWellPosed) {k : ℕ} (hk : 7 ≤ k) (t : ℝ) (g : SA) (u : SX) :
    completedAction 𝒮 k t (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAct t g u) := by
  unfold completedAction ScaledGaugeSliceSystem.gaugeAct
  rw [bilinearExtension_toCompletedLevel _ _ _ _ (hV.isTameBilinear_configAction (k + 2) (k + 1) (by omega) (by omega)).1,
    continuousExtension_toCompletedLevel _ _ _ ((hV.isSmoothFirstOrderPath_covariantDeriv (k + 1)).1 t),
    bilinearExtension_toCompletedLevel _ _ _ _ (hV.isTameBilinear_inhomogeneousTerm (k + 2) (k + 1) (by omega) (by omega)).2, map_add]

lemma covariantDeriv_eq_configRightMul_sub_configLeftMul (hV : 𝒮.IsWellPosed) {k : ℕ} (hk : 7 ≤ k) (t : ℝ) {j : ℕ} (hj : j ≤ k + 1)
    {a : 𝒮.algebraScale.CompletedLevel (k + 2)} (ha : a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covariantDeriv t) (𝒮.algebraScale.inclusion (k + 2) (j + 1) a) =
      𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale j (k + 1) j 𝒮.configRightMul (𝒮.algebraScale.inclusion (k + 2) j a) x -
      𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) j j 𝒮.configLeftMul (completedAction 𝒮 k t a x) (𝒮.algebraScale.inclusion (k + 2) j a) := by
  refine closure_minimal (t := {a : 𝒮.algebraScale.CompletedLevel (k + 2) |
    𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covariantDeriv t) (𝒮.algebraScale.inclusion (k + 2) (j + 1) a) =
      𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale j (k + 1) j 𝒮.configRightMul (𝒮.algebraScale.inclusion (k + 2) j a) x -
      𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) j j 𝒮.configLeftMul (completedAction 𝒮 k t a x) (𝒮.algebraScale.inclusion (k + 2) j a)}) ?_
    (isClosed_eq (by fun_prop) (by unfold completedAction; fun_prop)) ha
  rintro _ ⟨g, hg, rfl⟩
  simp only [mem_ofPred_eq]
  refine (denseRange_toCompletedLevel 𝒮.configScale (k + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by unfold completedAction; fun_prop)) fun u => ?_
  rw [completedAction_toCompletedLevel hV hk, inclusion_toCompletedLevel _ (by omega), inclusion_toCompletedLevel _ (by omega), continuousExtension_toCompletedLevel _ _ _ ((hV.isSmoothFirstOrderPath_covariantDeriv j).1 t),
    bilinearExtension_toCompletedLevel _ _ _ _ (hV.isTameBilinear_configRightMul (k + 1) j (by omega) hj).2,
    bilinearExtension_toCompletedLevel _ _ _ _ (hV.isTameBilinear_configLeftMul (k + 1) j (by omega) hj).1, ← map_sub, ← hV.covariantDeriv_eq_sub t g hg u]

lemma norm_inclusion_zero_le_of_mem_closure_gaugeGroup (hV : 𝒮.IsWellPosed) {k : ℕ} (hk : 7 ≤ k) (T : ℝ) : ∃ C, ∀ t, |t| ≤ T →
    ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ x : 𝒮.configScale.CompletedLevel (k + 1), ‖𝒮.algebraScale.inclusion (k + 2) 0 a‖ ≤
      C * (1 + ‖𝒮.configScale.inclusion (k + 1) 0 x‖ + ‖𝒮.configScale.inclusion (k + 1) 0 (completedAction 𝒮 k t a x)‖) := by
  obtain ⟨C, hC⟩ := hV.exists_uniform_bound_act T
  refine ⟨C, fun t ht a ha => closure_minimal (t := {a : 𝒮.algebraScale.CompletedLevel (k + 2) | ∀ x : 𝒮.configScale.CompletedLevel (k + 1),
    ‖𝒮.algebraScale.inclusion (k + 2) 0 a‖ ≤
      C * (1 + ‖𝒮.configScale.inclusion (k + 1) 0 x‖ + ‖𝒮.configScale.inclusion (k + 1) 0 (completedAction 𝒮 k t a x)‖)}) ?_ ?_ ha⟩
  · rintro _ ⟨g, hg, rfl⟩
    simp only [mem_ofPred_eq]
    intro x
    refine (denseRange_toCompletedLevel 𝒮.configScale (k + 1)).induction_on x
      (isClosed_le (by fun_prop) (by unfold completedAction; fun_prop)) fun u => ?_
    rw [completedAction_toCompletedLevel hV hk, inclusion_toCompletedLevel _ (Nat.zero_le _), inclusion_toCompletedLevel _ (Nat.zero_le _), inclusion_toCompletedLevel _ (Nat.zero_le _),
      norm_toCompletedLevel, norm_toCompletedLevel, norm_toCompletedLevel]
    exact hC t ht g hg u
  · simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by unfold completedAction; fun_prop)

lemma isEventuallyBounded_of_completedAction (hV : 𝒮.IsWellPosed) {k : ℕ} (hk : 7 ≤ k) {t : ℕ → ℝ} {t₀ : ℝ}
    {x : ℕ → 𝒮.configScale.CompletedLevel (k + 1)} {a : ℕ → 𝒮.algebraScale.CompletedLevel (k + 2)}
    (ha : ∀ n, a n ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)) (ht : Tendsto t atTop (𝓝 t₀))
    (hx : IsEventuallyBounded x) (hy : IsEventuallyBounded fun n => completedAction 𝒮 k (t n) (a n) (x n)) : IsEventuallyBounded a := by
  have hN : ∀ j, Tendsto (fun n => 𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covariantDeriv (t n))) atTop
      (𝓝 (𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covariantDeriv t₀))) := fun j =>
    ((hV.isSmoothFirstOrderPath_covariantDeriv j).2.continuous.tendsto t₀).comp ht
  have hest := fun j => exists_norm_le_continuousExtension_add_inclusion 𝒮.algebraScale 𝒮.formScale j (𝒮.covariantDeriv t₀) ((hV.isSmoothFirstOrderPath_covariantDeriv j).1 t₀) (hV.exists_levelNorm_succ_le_covariantDeriv t₀ j)
  have hbd : ∀ j, j ≤ k + 2 → IsEventuallyBounded fun n => 𝒮.algebraScale.inclusion (k + 2) j (a n) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨C, hC⟩ := norm_inclusion_zero_le_of_mem_closure_gaugeGroup hV hk (|t₀| + 1)
      have hT : ∀ᶠ n in atTop, |t n| ≤ |t₀| + 1 :=
        (((continuous_abs.tendsto t₀).comp ht).eventually (gt_mem_nhds (lt_add_one |t₀|))).mono
          fun _ h => h.le
      obtain ⟨A, hA⟩ := IsEventuallyBounded.clm_apply (T := fun _ => 𝒮.configScale.inclusion (k + 1) 0)
        (IsEventuallyBounded.of_tendsto tendsto_const_nhds) hx
      obtain ⟨B, hB⟩ := IsEventuallyBounded.clm_apply (T := fun _ => 𝒮.configScale.inclusion (k + 1) 0)
        (IsEventuallyBounded.of_tendsto tendsto_const_nhds) hy
      refine ⟨|C| * (1 + A + B), ?_⟩
      filter_upwards [hT, hA, hB] with n h1 h2 h3
      exact (hC (t n) h1 (a n) (ha n) (x n)).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (by gcongr))
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      obtain ⟨C, hC, est⟩ := hest j
      refine isEventuallyBounded_of_norm_le hC (hN j) est ?_ ?_
      · simp only [fun n => covariantDeriv_eq_configRightMul_sub_configLeftMul hV hk (t n) (j := j) (by omega) (ha n) (x n)]
        exact (IsEventuallyBounded.bilinear_apply _ ih hx).sub (IsEventuallyBounded.bilinear_apply _ hy ih)
      · simp only [inclusion_inclusion 𝒮.algebraScale hj (Nat.le_succ j)]
        exact ih
  simpa [inclusion_self] using hbd (k + 2) le_rfl

lemma exists_log_of_mem_closure_gaugeGroup (hV : 𝒮.IsWellPosed) {m : ℕ} (hm : 9 ≤ m) :
    ∃ ψ : 𝒮.algebraScale.CompletedLevel m → 𝒮.infinitesimalScale.CompletedLevel m, Tendsto ψ (𝓝 (𝒮.algebraScale.toCompletedLevel m 𝒮.one)) (𝓝 0) ∧
      ∀ᶠ a in 𝓝 (𝒮.algebraScale.toCompletedLevel m 𝒮.one), a ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) →
        𝒮.expCompletedLevel m (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (ψ a)) = a := by
  have h1 : ∀ x, 𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x (𝒮.algebraScale.toCompletedLevel m 𝒮.one) = x := by
    intro x
    refine (denseRange_toCompletedLevel 𝒮.algebraScale m).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    rw [bilinearExtension_toCompletedLevel _ _ _ _ (hV.isTameBilinear_mul m m (by omega) le_rfl).1, (hV.one_mul_and_mul_one u).2]
  have hd : HasStrictFDerivAt (𝒮.expCompletedLevel m) (1 : _ →L[ℝ] _) 0 := hasStrictFDerivAt_exp_apply _ _ h1
  have h0 : 𝒮.expCompletedLevel m 0 = 𝒮.algebraScale.toCompletedLevel m 𝒮.one := by simp [ScaledGaugeSliceSystem.expCompletedLevel]
  have hjl : ∀ ξ, 𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge ξ) = ξ := by
    intro x
    refine (denseRange_toCompletedLevel 𝒮.infinitesimalScale m).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    rw [continuousExtension_toCompletedLevel _ _ _ (hV.isBoundedLinear_generatorEmbedding m), continuousExtension_toCompletedLevel _ _ _ (hV.isBoundedLinear_generatorProjection m), hV.generatorProjection_generatorEmbedding_apply]
  obtain ⟨ε, hε, hlog⟩ := hV.exists_log_mem m hm
  obtain ⟨ψ, hψ, hψ'⟩ := exists_local_inverse_mem_of_hasStrictFDerivAt hd (S := 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup)
    (R := {η | 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge η) = η})
    (isClosed_eq (by fun_prop) (by fun_prop)) hε (by
      intro η h h'
      obtain ⟨ξ, rfl⟩ := hlog η h h'
      simp only [mem_ofPred_eq, hjl])
  rw [h0] at hψ hψ'
  refine ⟨fun a => 𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge (ψ a), ?_, ?_⟩
  · have := ((𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge).continuous.tendsto 0).comp hψ
    rwa [map_zero] at this
  · filter_upwards [hψ'] with a h ha
    obtain ⟨h2, h3⟩ := h ha
    rw [show 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.ofInfinitesimalGauge (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.toInfinitesimalGauge (ψ a)) = ψ a from h3, h2]

lemma exists_tendsto_subseq_of_tendsto_completedAction [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] (hV : 𝒮.IsWellPosed) {k : ℕ} (hk : 7 ≤ k) {t : ℕ → ℝ} {t₀ : ℝ}
    {x : ℕ → 𝒮.configScale.CompletedLevel (k + 1)} {x₀ y : 𝒮.configScale.CompletedLevel (k + 1)} {a : ℕ → 𝒮.algebraScale.CompletedLevel (k + 2)}
    (ha : ∀ n, a n ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)) (ht : Tendsto t atTop (𝓝 t₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto (fun n => completedAction 𝒮 k (t n) (a n) (x n)) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (a₀ : 𝒮.algebraScale.CompletedLevel (k + 2)), StrictMono φ ∧ Tendsto (fun n => a (φ n)) atTop (𝓝 a₀) := by
  have hN : ∀ j, Tendsto (fun n => 𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covariantDeriv (t n))) atTop
      (𝓝 (𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covariantDeriv t₀))) := fun j =>
    ((hV.isSmoothFirstOrderPath_covariantDeriv j).2.continuous.tendsto t₀).comp ht
  have hest := fun j => exists_norm_le_continuousExtension_add_inclusion 𝒮.algebraScale 𝒮.formScale j (𝒮.covariantDeriv t₀) ((hV.isSmoothFirstOrderPath_covariantDeriv j).1 t₀) (hV.exists_levelNorm_succ_le_covariantDeriv t₀ j)
  have hb : IsEventuallyBounded a := isEventuallyBounded_of_completedAction hV hk ha ht (IsEventuallyBounded.of_tendsto hx) (IsEventuallyBounded.of_tendsto hy)
  have hc : IsCompactOperator (𝒮.algebraScale.inclusion (k + 2) (k + 1)) :=
    ((Fact.out : ApproximableIsClosedIdeal) _ _ ℝ).2.2.2.2.2.2.2.1 _
      (((Fact.out : InclusionProperties) SA 𝒮.algebraScale).2.1 hV.isAdmissible_algebra.hasCompactEmbedding (k + 2) (k + 1) (by omega))
  obtain ⟨φ, c, hφ, hc⟩ := exists_subseq_tendsto_of_isCompactOperator hc hb
  have hφ' := hφ.tendsto_atTop
  obtain ⟨C, hC, est⟩ := hest (k + 1)
  have e := fun n => covariantDeriv_eq_configRightMul_sub_configLeftMul hV hk (t n) (j := k + 1) le_rfl (ha n) (x n)
  have e0 : ∀ n, 𝒮.algebraScale.inclusion (k + 2) (k + 1 + 1) (a n) = a n := fun n => by
    rw [show 𝒮.algebraScale.inclusion (k + 2) (k + 1 + 1) = 1 from inclusion_self _ _]; rfl
  simp only [e0] at e
  have h1 := ((((𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (k + 1) (k + 1) (k + 1) 𝒮.configRightMul).continuous₂).tendsto _).comp
    (hc.prodMk_nhds (hx.comp hφ'))).sub
    ((((𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) (k + 1) (k + 1) 𝒮.configLeftMul).continuous₂).tendsto _).comp
    ((hy.comp hφ').prodMk_nhds hc))
  obtain ⟨a₀, h⟩ := exists_tendsto_of_norm_le hC ((hN (k + 1)).comp hφ') est (hb.comp_tendsto_atTop hφ')
    (h1.congr fun n => (e (φ n)).symm) hc
  exact ⟨φ, a₀, hφ, h⟩

end ProperGaugeAction
end MonopoleEquations
