import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace SliceEquationRegularity
open InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem zero_le_levelNorm (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.levelNorm k u := Real.sqrt_nonneg _

theorem denseRange_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := (hS S σ S σ k k).2.2.1

theorem injective_toCompletedLevel (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  (hS S σ S σ k k).2.2.2.1

theorem levelNorm_le_levelNorm_of_le (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.levelNorm k u ≤ σ.levelNorm j u := (hS S σ S σ j k).2.2.2.2.1 u h

theorem inclusion_toCompletedLevel_apply (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := ((hS S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem inclusion_refl (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 :=
  (hS S σ S σ k k).2.2.2.2.2.2.1

theorem inclusion_refl_apply (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (x : σ.CompletedLevel k) : σ.inclusion k k x = x := by
  rw [inclusion_refl hS]; rfl

theorem continuousExtension_toCompletedLevel_apply (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hS S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u

theorem isBounded_add_and_continuousExtension_add (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P P' : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (hb' : σ.IsBoundedLinear σ' j k P') :
    σ.IsBoundedLinear σ' j k (P + P') ∧ σ.continuousExtension σ' j k (P + P') = σ.continuousExtension σ' j k P + σ.continuousExtension σ' j k P' := by
  have := (hS S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.1 P P' 1 hb hb'
  simpa using this

theorem bilinearExtension_toCompletedLevel_apply (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hb : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  ((hS S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q hb u v

theorem isBoundedLinear_mono (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k j' k' : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (hj : j ≤ j') (hk : k' ≤ k) : σ.IsBoundedLinear σ' j' k' P := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨max C 0, fun u => ?_⟩
  calc σ'.levelNorm k' (P u) ≤ σ'.levelNorm k (P u) := levelNorm_le_levelNorm_of_le hS σ' hk _
    _ ≤ C * σ.levelNorm j u := hC u
    _ ≤ max C 0 * σ.levelNorm j u := mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_levelNorm _ _ _)
    _ ≤ max C 0 * σ.levelNorm j' u := mul_le_mul_of_nonneg_left (levelNorm_le_levelNorm_of_le hS σ hj u) (le_max_right _ _)

theorem isBoundedBilinear_mono (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k i' j' k' : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hb : σ.IsBoundedBilinear σ' σ'' i j k Q) (hi : i ≤ i') (hj : j ≤ j') (hk : k' ≤ k) :
    σ.IsBoundedBilinear σ' σ'' i' j' k' Q := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨max C 0, fun u v => ?_⟩
  have h0 := le_max_right C 0
  calc σ''.levelNorm k' (Q u v) ≤ σ''.levelNorm k (Q u v) := levelNorm_le_levelNorm_of_le hS σ'' hk _
    _ ≤ C * σ.levelNorm i u * σ'.levelNorm j v := hC u v
    _ ≤ max C 0 * σ.levelNorm i u * σ'.levelNorm j v := by
        gcongr
        · exact zero_le_levelNorm _ _ _
        · exact zero_le_levelNorm _ _ _
        · exact le_max_left _ _
    _ ≤ max C 0 * σ.levelNorm i' u * σ'.levelNorm j' v := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (levelNorm_le_levelNorm_of_le hS σ hi u) h0) (levelNorm_le_levelNorm_of_le hS σ' hj v)
          (zero_le_levelNorm _ _ _) (mul_nonneg h0 (zero_le_levelNorm _ _ _))

theorem isBoundedLinear_of_isBoundedBilinear_left (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {m j : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' m j j Q) (u : S) : σ'.IsBoundedLinear σ'' j j (Q u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * σ.levelNorm m u, fun v => hC u v⟩

theorem isBoundedLinear_flip_of_isBoundedBilinear_right (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {m j : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' j m j Q) (v : S') : σ.IsBoundedLinear σ'' j j (Q.flip v) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * σ'.levelNorm m v, fun u => by rw [LinearMap.flip_apply, mul_right_comm]; exact hC u v⟩

theorem completedLevel_clm_ext (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : σ.CompletedLevel k →L[ℝ] E) (h : ∀ u, f (σ.toCompletedLevel k u) = g (σ.toCompletedLevel k u)) : f = g :=
  ContinuousLinearMap.coeFn_injective ((denseRange_toCompletedLevel hS σ k).equalizer f.continuous g.continuous (funext h))

theorem inclusion_comp_continuousExtension (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k j' k' : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (hb' : σ.IsBoundedLinear σ' j' k' P) (hj : j ≤ j') (hk : k ≤ k') (x : σ.CompletedLevel j') :
    σ'.inclusion k' k (σ.continuousExtension σ' j' k' P x) = σ.continuousExtension σ' j k P (σ.inclusion j' j x) := by
  have := completedLevel_clm_ext hS σ j' (σ'.inclusion k' k ∘L σ.continuousExtension σ' j' k' P) (σ.continuousExtension σ' j k P ∘L σ.inclusion j' j)
    (fun u => by
      simp only [ContinuousLinearMap.comp_apply, continuousExtension_toCompletedLevel_apply hS σ σ' hb', inclusion_toCompletedLevel_apply hS σ' hk,
        inclusion_toCompletedLevel_apply hS σ hj, continuousExtension_toCompletedLevel_apply hS σ σ' hb])
  exact DFunLike.congr_fun this x

theorem inclusion_comp_inclusion (hS : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ j)
    (x : σ.CompletedLevel j) : σ.inclusion k' k (σ.inclusion j k' x) = σ.inclusion j k x := by
  have := completedLevel_clm_ext hS σ j (σ.inclusion k' k ∘L σ.inclusion j k') (σ.inclusion j k)
    (fun u => by
      simp only [ContinuousLinearMap.comp_apply, inclusion_toCompletedLevel_apply hS σ hk', inclusion_toCompletedLevel_apply hS σ hk,
        inclusion_toCompletedLevel_apply hS σ (hk.trans hk')])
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
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, bilinearExtension_toCompletedLevel_apply hS σ σ' σ'' hb',
      inclusion_toCompletedLevel_apply hS σ'' hk, inclusion_toCompletedLevel_apply hS σ hi, inclusion_toCompletedLevel_apply hS σ' hj, bilinearExtension_toCompletedLevel_apply hS σ σ' σ'' hb])
  exact congrFun this (x, y)

theorem exists_preimage_toCompletedLevel_of_lift_succ (hS : ContinuousExtensionProperties) (hI : InclusionProperties) (σ : InnerProductScale S) (hg : σ.IsAdmissible) (k : ℕ)
    (R : ∀ m : ℕ, σ.CompletedLevel (m + 1) → Prop) (x : σ.CompletedLevel (k + 1)) (h0 : R k x)
    (hstep : ∀ m, k ≤ m → ∀ x : σ.CompletedLevel (m + 1), R m x →
      ∃ x' : σ.CompletedLevel (m + 2), σ.inclusion (m + 2) (m + 1) x' = x ∧ R (m + 1) x') :
    ∃ u, σ.toCompletedLevel (k + 1) u = x := by
  have key : ∀ m, k ≤ m → ∃ y : σ.CompletedLevel (m + 1), σ.inclusion (m + 1) (k + 1) y = x ∧ R m y := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨x, inclusion_refl_apply hS σ _ x, h0⟩
    | succ m hm ih =>
      obtain ⟨y, hy, hR⟩ := ih
      obtain ⟨y', hy', hR'⟩ := hstep m hm y hR
      refine ⟨y', ?_, hR'⟩
      rw [← inclusion_comp_inclusion hS σ (by omega : k + 1 ≤ m + 1) (by omega : m + 1 ≤ m + 1 + 1) y']
      exact (congrArg (σ.inclusion (m + 1) (k + 1)) hy').trans hy
  exact (hI S σ).2.2.1 hg.hasInjectiveInclusion hg.isCompleteAllLevels (k + 1) x fun m hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨y, hy, -⟩ := key m' (by omega)
    exact ⟨y, hy⟩

end SliceEquationRegularity
end MonopoleEquations
