import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace CompletedScaleBilinearExtension
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem levelNorm_apply_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem denseRange_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := (hS S σ S σ k k).2.2.1

theorem levelNorm_le_of_le (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.levelNorm k u ≤ σ.levelNorm j u := (hS S σ S σ j k).2.2.2.2.1 u h

theorem inclusion_comp_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := ((hS S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem inclusion_self_eq_one (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 :=
  (hS S σ S σ k k).2.2.2.2.2.2.1

theorem inclusion_self_apply_eq (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (x : σ.CompletedLevel k) : σ.inclusion k k x = x := by
  rw [inclusion_self_eq_one hS]; rfl

theorem continuousExtension_extends (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hS S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u

theorem continuousExtension_of_add (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P P' : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (hb' : σ.IsBoundedLinear σ' j k P') :
    σ.IsBoundedLinear σ' j k (P + P') ∧ σ.continuousExtension σ' j k (P + P') = σ.continuousExtension σ' j k P + σ.continuousExtension σ' j k P' := by
  have := (hS S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.1 P P' 1 hb hb'
  simpa using this

theorem bilinearExtension_extends (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hb : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  ((hS S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q hb u v

theorem isBoundedLinear_mono (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k j' k' : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (hj : j ≤ j') (hk : k' ≤ k) : σ.IsBoundedLinear σ' j' k' P := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨max C 0, fun u => ?_⟩
  calc σ'.levelNorm k' (P u) ≤ σ'.levelNorm k (P u) := levelNorm_le_of_le hS σ' hk _
    _ ≤ C * σ.levelNorm j u := hC u
    _ ≤ max C 0 * σ.levelNorm j u := mul_le_mul_of_nonneg_right (le_max_left _ _) (levelNorm_apply_nonneg _ _ _)
    _ ≤ max C 0 * σ.levelNorm j' u := mul_le_mul_of_nonneg_left (levelNorm_le_of_le hS σ hj u) (le_max_right _ _)

theorem isBoundedBilinear_mono (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k i' j' k' : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hb : σ.IsBoundedBilinear σ' σ'' i j k Q) (hi : i ≤ i') (hj : j ≤ j') (hk : k' ≤ k) :
    σ.IsBoundedBilinear σ' σ'' i' j' k' Q := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨max C 0, fun u v => ?_⟩
  have h0 := le_max_right C 0
  calc σ''.levelNorm k' (Q u v) ≤ σ''.levelNorm k (Q u v) := levelNorm_le_of_le hS σ'' hk _
    _ ≤ C * σ.levelNorm i u * σ'.levelNorm j v := hC u v
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j v := by
        gcongr
        · exact levelNorm_apply_nonneg _ _ _
        · exact levelNorm_apply_nonneg _ _ _
        · exact le_max_left _ _
    _ ≤ max C 0 * σ.levelNorm i' u * σ'.levelNorm j' v := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (levelNorm_le_of_le hS σ hi u) h0) (levelNorm_le_of_le hS σ' hj v)
          (levelNorm_apply_nonneg _ _ _) (mul_nonneg h0 (levelNorm_apply_nonneg _ _ _))

theorem isBoundedLinear_of_isBoundedBilinear_left (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {m j : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' m j j Q) (u : S) : σ'.IsBoundedLinear σ'' j j (Q u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * σ.levelNorm m u, fun v => hC u v⟩

theorem continuousLinearMap_ext_on_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : σ.CompletedLevel k →L[ℝ] E) (h : ∀ u, f (σ.toCompletedLevel k u) = g (σ.toCompletedLevel k u)) : f = g :=
  ContinuousLinearMap.coeFn_injective ((denseRange_toCompletedLevel hS σ k).equalizer f.continuous g.continuous (funext h))

theorem continuousExtension_comm_inclusion (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k j' k' : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (hb' : σ.IsBoundedLinear σ' j' k' P) (hj : j ≤ j') (hk : k ≤ k') (x : σ.CompletedLevel j') :
    σ'.inclusion k' k (σ.continuousExtension σ' j' k' P x) = σ.continuousExtension σ' j k P (σ.inclusion j' j x) := by
  have := continuousLinearMap_ext_on_toCompletedLevel hS σ j' (σ'.inclusion k' k ∘L σ.continuousExtension σ' j' k' P) (σ.continuousExtension σ' j k P ∘L σ.inclusion j' j)
    (fun u => by
      simp only [ContinuousLinearMap.comp_apply, continuousExtension_extends hS σ σ' hb', inclusion_comp_toCompletedLevel hS σ' hk,
        inclusion_comp_toCompletedLevel hS σ hj, continuousExtension_extends hS σ σ' hb])
  exact DFunLike.congr_fun this x

theorem inclusion_trans (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ j)
    (x : σ.CompletedLevel j) : σ.inclusion k' k (σ.inclusion j k' x) = σ.inclusion j k x := by
  have := continuousLinearMap_ext_on_toCompletedLevel hS σ j (σ.inclusion k' k ∘L σ.inclusion j k') (σ.inclusion j k)
    (fun u => by
      simp only [ContinuousLinearMap.comp_apply, inclusion_comp_toCompletedLevel hS σ hk', inclusion_comp_toCompletedLevel hS σ hk,
        inclusion_comp_toCompletedLevel hS σ (hk.trans hk')])
  exact DFunLike.congr_fun this x

theorem inclusion_bilinearExtension (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'')
    {i j k i' j' k' : ℕ} {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hb : σ.IsBoundedBilinear σ' σ'' i j k Q)
    (hb' : σ.IsBoundedBilinear σ' σ'' i' j' k' Q) (hi : i ≤ i') (hj : j ≤ j') (hk : k ≤ k')
    (x : σ.CompletedLevel i') (y : σ'.CompletedLevel j') :
    σ''.inclusion k' k (σ.bilinearExtension σ' σ'' i' j' k' Q x y) =
      σ.bilinearExtension σ' σ'' i j k Q (σ.inclusion i' i x) (σ'.inclusion j' j y) := by
  have hd : DenseRange (Prod.map (σ.toCompletedLevel i') (σ'.toCompletedLevel j')) := (denseRange_toCompletedLevel hS σ i').prodMap (denseRange_toCompletedLevel hS σ' j')
  have hc1 : Continuous (fun p : σ.CompletedLevel i' × σ'.CompletedLevel j' =>
      σ''.inclusion k' k (σ.bilinearExtension σ' σ'' i' j' k' Q p.1 p.2)) := by fun_prop
  have hc2 : Continuous (fun p : σ.CompletedLevel i' × σ'.CompletedLevel j' =>
      σ.bilinearExtension σ' σ'' i j k Q (σ.inclusion i' i p.1) (σ'.inclusion j' j p.2)) := by fun_prop
  have := hd.equalizer hc1 hc2 (funext fun p => by
    rcases p with ⟨u, v⟩
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, bilinearExtension_extends hS σ σ' σ'' hb',
      inclusion_comp_toCompletedLevel hS σ'' hk, inclusion_comp_toCompletedLevel hS σ hi, inclusion_comp_toCompletedLevel hS σ' hj, bilinearExtension_extends hS σ σ' σ'' hb])
  exact congrFun this (x, y)

theorem exists_toCompletedLevel_eq_pair_of_bootstrap (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (hg : σ.IsAdmissible)
    (hg' : σ'.IsAdmissible) (k : ℕ) (x : σ.CompletedLevel (k + 1)) (ψ : σ'.CompletedLevel (k + 1))
    (hstep : ∀ m, k ≤ m → ∀ (a : σ.CompletedLevel (m + 1)) (b : σ'.CompletedLevel (m + 1)), σ.inclusion (m + 1) (k + 1) a = x →
      σ'.inclusion (m + 1) (k + 1) b = ψ →
      ∃ (a' : σ.CompletedLevel (m + 2)) (b' : σ'.CompletedLevel (m + 2)), σ.inclusion (m + 2) (m + 1) a' = a ∧
        σ'.inclusion (m + 2) (m + 1) b' = b) :
    (∃ u, σ.toCompletedLevel (k + 1) u = x) ∧ ∃ s, σ'.toCompletedLevel (k + 1) s = ψ := by
  have key : ∀ m, k ≤ m → ∃ (a : σ.CompletedLevel (m + 1)) (b : σ'.CompletedLevel (m + 1)), σ.inclusion (m + 1) (k + 1) a = x ∧
      σ'.inclusion (m + 1) (k + 1) b = ψ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨x, ψ, inclusion_self_apply_eq hS σ _ x, inclusion_self_apply_eq hS σ' _ ψ⟩
    | succ m hm ih =>
      obtain ⟨a, b, ha, hb⟩ := ih
      obtain ⟨a', b', ha', hb'⟩ := hstep m hm a b ha hb
      refine ⟨a', b', ?_, ?_⟩
      · rw [← inclusion_trans hS σ (by omega : k + 1 ≤ m + 1) (by omega : m + 1 ≤ m + 1 + 1) a']
        exact (congrArg (σ.inclusion (m + 1) (k + 1)) ha').trans ha
      · rw [← inclusion_trans hS σ' (by omega : k + 1 ≤ m + 1) (by omega : m + 1 ≤ m + 1 + 1) b']
        exact (congrArg (σ'.inclusion (m + 1) (k + 1)) hb').trans hb
  constructor
  · exact (hI S σ).2.2.1 hg.hasInjectiveInclusion hg.isCompleteAllLevels (k + 1) x fun m hm => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨a, -, ha, -⟩ := key m' (by omega)
      exact ⟨a, ha⟩
  · exact (hI S' σ').2.2.1 hg'.hasInjectiveInclusion hg'.isCompleteAllLevels (k + 1) ψ fun m hm => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨-, b, -, hb⟩ := key m' (by omega)
      exact ⟨b, hb⟩

theorem inclusion_injective (hI : InclusionProperties) (σ : InnerProductScale S) (hg : σ.IsAdmissible) {j k : ℕ} (h : k ≤ j) :
    Function.Injective (σ.inclusion j k) :=
  (hI S σ).1 hg.hasInjectiveInclusion j k h

end CompletedScaleBilinearExtension
end MonopoleEquations
