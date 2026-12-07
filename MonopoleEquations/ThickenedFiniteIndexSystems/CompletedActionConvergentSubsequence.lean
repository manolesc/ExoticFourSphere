import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.ThickenedFiniteIndexSystems.EventuallyBoundedSequences
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace CompletedActionProperness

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

lemma scaleInclusion_self (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.2.2.2.1

lemma continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

lemma bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

lemma scaleInclusion_scaleInclusion (σ : InnerProductScale S) {j l k : ℕ} (h1 : l ≤ j) (h2 : k ≤ l) (w : σ.CompletedLevel j) :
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

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [Fact ContinuousExtensionProperties] {𝒮 : ScaledGaugeSystem SX SY SL SA ST}

def completedAction (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) (t : ℝ) (a : 𝒮.algebraScale.CompletedLevel (k + 2)) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.configScale.CompletedLevel (k + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep a x +
    𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) a) a

lemma completedAction_toCompletedLevel (hV : 𝒮.IsAdmissible) {k : ℕ} (hk : 7 ≤ k) (t : ℝ) (g : SA) (u : SX) :
    completedAction 𝒮 k t (𝒮.algebraScale.toCompletedLevel (k + 2) g) (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAction t g u) := by
  unfold completedAction ScaledGaugeSystem.gaugeAction
  rw [bilinearExtension_toCompletedLevel _ _ _ _ (hV.configRep_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).1,
    continuousExtension_toCompletedLevel _ _ _ ((hV.smoothFirstOrder_covariantDeriv (k + 1)).1 t),
    bilinearExtension_toCompletedLevel _ _ _ _ (hV.derivCoupling_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).2, map_add]

lemma covDeriv_inclusion_eq_sub_of_mem_closure (hV : 𝒮.IsAdmissible) {k : ℕ} (hk : 7 ≤ k) (t : ℝ) {j : ℕ} (hj : j ≤ k + 1)
    {a : 𝒮.algebraScale.CompletedLevel (k + 2)} (ha : a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covDeriv t) (𝒮.algebraScale.inclusion (k + 2) (j + 1) a) =
      𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale j (k + 1) j 𝒮.gaugeMulConfig (𝒮.algebraScale.inclusion (k + 2) j a) x -
      𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) j j 𝒮.configMulGauge (completedAction 𝒮 k t a x) (𝒮.algebraScale.inclusion (k + 2) j a) := by
  refine closure_minimal (t := {a : 𝒮.algebraScale.CompletedLevel (k + 2) |
    𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covDeriv t) (𝒮.algebraScale.inclusion (k + 2) (j + 1) a) =
      𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale j (k + 1) j 𝒮.gaugeMulConfig (𝒮.algebraScale.inclusion (k + 2) j a) x -
      𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) j j 𝒮.configMulGauge (completedAction 𝒮 k t a x) (𝒮.algebraScale.inclusion (k + 2) j a)}) ?_
    (isClosed_eq (by fun_prop) (by unfold completedAction; fun_prop)) ha
  rintro _ ⟨g, hg, rfl⟩
  simp only [mem_ofPred_eq]
  refine (denseRange_toCompletedLevel 𝒮.configScale (k + 1)).induction_on x
    (isClosed_eq (by fun_prop) (by unfold completedAction; fun_prop)) fun u => ?_
  rw [completedAction_toCompletedLevel hV hk, inclusion_toCompletedLevel _ (by omega), inclusion_toCompletedLevel _ (by omega), continuousExtension_toCompletedLevel _ _ _ ((hV.smoothFirstOrder_covariantDeriv j).1 t),
    bilinearExtension_toCompletedLevel _ _ _ _ (hV.gaugeMulConfig_isTameBilinear (k + 1) j (by omega) hj).2,
    bilinearExtension_toCompletedLevel _ _ _ _ (hV.configMulGauge_isTameBilinear (k + 1) j (by omega) hj).1, ← map_sub, ← hV.covariantDeriv_eq_sub t g hg u]

lemma exists_norm_inclusion_zero_le (hV : 𝒮.IsAdmissible) (m : ℕ) : ∃ C, ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup),
    ‖𝒮.algebraScale.inclusion m 0 a‖ ≤ C := by
  obtain ⟨C, hC⟩ := hV.exists_levelNorm_zero_le
  refine ⟨C, fun a ha => closure_minimal (t := {a : 𝒮.algebraScale.CompletedLevel m | ‖𝒮.algebraScale.inclusion m 0 a‖ ≤ C}) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) ha⟩
  rintro _ ⟨g, hg, rfl⟩
  simp only [mem_ofPred_eq]
  rw [inclusion_toCompletedLevel _ (Nat.zero_le m), norm_toCompletedLevel]
  exact hC g hg

lemma exists_local_logarithm_near_one (hV : 𝒮.IsAdmissible) {m : ℕ} (hm : 9 ≤ m) :
    ∃ ψ : 𝒮.algebraScale.CompletedLevel m → 𝒮.infinitesimalScale.CompletedLevel m, Tendsto ψ (𝓝 (𝒮.algebraScale.toCompletedLevel m 𝒮.one)) (𝓝 0) ∧
      ∀ᶠ a in 𝓝 (𝒮.algebraScale.toCompletedLevel m 𝒮.one), a ∈ closure (𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup) →
        𝒮.expLevel m (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding (ψ a)) = a := by
  have h1 : ∀ x, 𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale m m m 𝒮.mul x (𝒮.algebraScale.toCompletedLevel m 𝒮.one) = x := by
    intro x
    refine (denseRange_toCompletedLevel 𝒮.algebraScale m).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    rw [bilinearExtension_toCompletedLevel _ _ _ _ (hV.mul_isTameBilinear m m (by omega) le_rfl).1, (hV.one_mul_and_mul_one u).2]
  have hd : HasStrictFDerivAt (𝒮.expLevel m) (1 : _ →L[ℝ] _) 0 := hasStrictFDerivAt_exp_apply _ _ h1
  have h0 : 𝒮.expLevel m 0 = 𝒮.algebraScale.toCompletedLevel m 𝒮.one := by simp [ScaledGaugeSystem.expLevel]
  have hjl : ∀ ξ, 𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.infinitesimalGaugeProjection (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding ξ) = ξ := by
    intro x
    refine (denseRange_toCompletedLevel 𝒮.infinitesimalScale m).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    rw [continuousExtension_toCompletedLevel _ _ _ (hV.isBoundedLinear_generatorInclusion m), continuousExtension_toCompletedLevel _ _ _ (hV.isBoundedLinear_generatorProjection m), hV.generatorProjection_generatorInclusion]
  obtain ⟨ε, hε, hlog⟩ := hV.mem_generators_of_exp_mem m hm
  obtain ⟨ψ, hψ, hψ'⟩ := exists_local_inverse_mem_of_isClosed hd (S := 𝒮.algebraScale.toCompletedLevel m '' 𝒮.gaugeGroup)
    (R := {η | 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.infinitesimalGaugeProjection η) = η})
    (isClosed_eq (by fun_prop) (by fun_prop)) hε (by
      intro η h h'
      obtain ⟨ξ, rfl⟩ := hlog η h h'
      simp only [mem_ofPred_eq, hjl])
  rw [h0] at hψ hψ'
  refine ⟨fun a => 𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.infinitesimalGaugeProjection (ψ a), ?_, ?_⟩
  · have := ((𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.infinitesimalGaugeProjection).continuous.tendsto 0).comp hψ
    rwa [map_zero] at this
  · filter_upwards [hψ'] with a h ha
    obtain ⟨h2, h3⟩ := h ha
    rw [show 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale m m 𝒮.infinitesimalEmbedding (𝒮.algebraScale.continuousExtension 𝒮.infinitesimalScale m m 𝒮.infinitesimalGaugeProjection (ψ a)) = ψ a from h3, h2]

lemma exists_tendsto_subseq_of_tendsto_completedAction [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] (hV : 𝒮.IsAdmissible) {k : ℕ} (hk : 7 ≤ k) {t : ℕ → ℝ} {t₀ : ℝ}
    {x : ℕ → 𝒮.configScale.CompletedLevel (k + 1)} {x₀ y : 𝒮.configScale.CompletedLevel (k + 1)} {a : ℕ → 𝒮.algebraScale.CompletedLevel (k + 2)}
    (ha : ∀ n, a n ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup)) (ht : Tendsto t atTop (𝓝 t₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto (fun n => completedAction 𝒮 k (t n) (a n) (x n)) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (a₀ : 𝒮.algebraScale.CompletedLevel (k + 2)), StrictMono φ ∧ Tendsto (fun n => a (φ n)) atTop (𝓝 a₀) := by
  have hN : ∀ j, Tendsto (fun n => 𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covDeriv (t n))) atTop
      (𝓝 (𝒮.algebraScale.continuousExtension 𝒮.formScale (j + 1) j (𝒮.covDeriv t₀))) := fun j =>
    ((hV.smoothFirstOrder_covariantDeriv j).2.continuous.tendsto t₀).comp ht
  have hest := fun j => exists_norm_le_continuousExtension_add_inclusion 𝒮.algebraScale 𝒮.formScale j (𝒮.covDeriv t₀) ((hV.smoothFirstOrder_covariantDeriv j).1 t₀) (hV.levelNorm_succ_le_covariantDeriv t₀ j)
  have hbd : ∀ j, j ≤ k + 2 → EventuallyBounded fun n => 𝒮.algebraScale.inclusion (k + 2) j (a n) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨C, hC⟩ := exists_norm_inclusion_zero_le hV (k + 2)
      exact ⟨C, Eventually.of_forall fun n => hC _ (ha n)⟩
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      obtain ⟨C, hC, est⟩ := hest j
      refine eventuallyBounded_of_norm_le_mul_add hC (hN j) est ?_ ?_
      · simp only [fun n => covDeriv_inclusion_eq_sub_of_mem_closure hV hk (t n) (j := j) (by omega) (ha n) (x n)]
        exact (EventuallyBounded.bilinear _ ih (EventuallyBounded.of_tendsto hx)).sub (EventuallyBounded.bilinear _ (EventuallyBounded.of_tendsto hy) ih)
      · simp only [scaleInclusion_scaleInclusion 𝒮.algebraScale hj (Nat.le_succ j)]
        exact ih
  have hb : EventuallyBounded a := by simpa [scaleInclusion_self] using hbd (k + 2) le_rfl
  have hc : IsCompactOperator (𝒮.algebraScale.inclusion (k + 2) (k + 1)) :=
    ((Fact.out : ApproximableIsClosedIdeal) _ _ ℝ).2.2.2.2.2.2.2.1 _
      (((Fact.out : InclusionProperties) SA 𝒮.algebraScale).2.1 hV.algebra_isAdmissible.hasCompactEmbedding (k + 2) (k + 1) (by omega))
  obtain ⟨φ, c, hφ, hc⟩ := exists_subseq_tendsto_of_isCompactOperator hc hb
  have hφ' := hφ.tendsto_atTop
  obtain ⟨C, hC, est⟩ := hest (k + 1)
  have e := fun n => covDeriv_inclusion_eq_sub_of_mem_closure hV hk (t n) (j := k + 1) le_rfl (ha n) (x n)
  have e0 : ∀ n, 𝒮.algebraScale.inclusion (k + 2) (k + 1 + 1) (a n) = a n := fun n => by
    rw [show 𝒮.algebraScale.inclusion (k + 2) (k + 1 + 1) = 1 from scaleInclusion_self _ _]; rfl
  simp only [e0] at e
  have h1 := ((((𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.formScale (k + 1) (k + 1) (k + 1) 𝒮.gaugeMulConfig).continuous₂).tendsto _).comp
    (hc.prodMk_nhds (hx.comp hφ'))).sub
    ((((𝒮.configScale.bilinearExtension 𝒮.algebraScale 𝒮.formScale (k + 1) (k + 1) (k + 1) 𝒮.configMulGauge).continuous₂).tendsto _).comp
    ((hy.comp hφ').prodMk_nhds hc))
  obtain ⟨a₀, h⟩ := exists_tendsto_of_norm_le_mul_add hC ((hN (k + 1)).comp hφ') est (hb.comp_tendsto hφ')
    (h1.congr fun n => (e (φ n)).symm) hc
  exact ⟨φ, a₀, hφ, h⟩

end CompletedActionProperness
end MonopoleEquations
