import MonopoleEquations.ThickenedFiniteIndexSystems.InjectiveClosedRangeEstimate
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LevelwiseConvergence
open InnerProductScale

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [Fact ContinuousExtensionProperties]

theorem norm_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1 u
theorem denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1
theorem inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u
theorem continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P)
    (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u
theorem bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j l : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j l Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel l (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).2.1 Q h u v

def ConvergesAtLevel (σ : InnerProductScale S) {ι : Type} (l : Filter ι) (k : ℕ) (u : ι → S) (v : S) : Prop :=
  Tendsto (fun n => σ.toCompletedLevel k (u n)) l (𝓝 (σ.toCompletedLevel k v))

variable {ι : Type} {l : Filter ι}

theorem convergesAtLevel_iff (σ : InnerProductScale S) (k : ℕ) (u : ι → S) (v : S) :
    ConvergesAtLevel σ l k u v ↔ Tendsto (fun n => σ.levelNorm k (u n - v)) l (𝓝 0) := by
  unfold ConvergesAtLevel; rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : ∀ n, ‖σ.toCompletedLevel k (u n) - σ.toCompletedLevel k v‖ = σ.levelNorm k (u n - v) := fun n => by rw [← map_sub, norm_toCompletedLevel]
  simp only [h]

theorem convergesAtLevel_mono {σ : InnerProductScale S} {j k : ℕ} (hkj : k ≤ j) {u : ι → S} {v : S} (h : ConvergesAtLevel σ l j u v) :
    ConvergesAtLevel σ l k u v := by
  have := ((σ.inclusion j k).continuous.tendsto _).comp h
  unfold ConvergesAtLevel; simpa [Function.comp_def, inclusion_toCompletedLevel σ hkj] using this

theorem convergesAtLevel_add {σ : InnerProductScale S} {k : ℕ} {u u' : ι → S} {v v' : S} (h : ConvergesAtLevel σ l k u v) (h' : ConvergesAtLevel σ l k u' v') :
    ConvergesAtLevel σ l k (fun n => u n + u' n) (v + v') := by
  unfold ConvergesAtLevel at *; simp only [map_add]; exact h.add h'

theorem convergesAtLevel_sub {σ : InnerProductScale S} {k : ℕ} {u u' : ι → S} {v v' : S} (h : ConvergesAtLevel σ l k u v) (h' : ConvergesAtLevel σ l k u' v') :
    ConvergesAtLevel σ l k (fun n => u n - u' n) (v - v') := by
  unfold ConvergesAtLevel at *; simp only [map_sub]; exact h.sub h'

theorem convergesAtLevel_sum_smul {N : ℕ} {σ : InnerProductScale S} {k : ℕ} {a : ι → RealCoordinateSpace N} {a₁ : RealCoordinateSpace N} (ha : Tendsto a l (𝓝 a₁))
    {u : Fin N → ι → S} {v : Fin N → S} (h : ∀ i, ConvergesAtLevel σ l k (u i) (v i)) :
    ConvergesAtLevel σ l k (fun n => ∑ i, a n i • u i n) (∑ i, a₁ i • v i) := by
  unfold ConvergesAtLevel at *; simp only [map_sum, map_smul]
  apply tendsto_finsetSum; intro i _
  exact (((EuclideanSpace.proj i : RealCoordinateSpace N →L[ℝ] ℝ).continuous.tendsto _).comp ha).smul (h i)

theorem convergesAtLevel_map_of_isBoundedLinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P)
    {u : ι → S} {v : S} (h : ConvergesAtLevel σ l j u v) : ConvergesAtLevel σ' l k (fun n => P (u n)) (P v) := by
  have := ((σ.continuousExtension σ' j k P).continuous.tendsto _).comp h
  unfold ConvergesAtLevel; simpa [Function.comp_def, continuousExtension_toCompletedLevel σ σ' hP] using this

theorem convergesAtLevel_map_of_continuous_family {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : ℝ → S →ₗ[ℝ] S'}
    (hB : ∀ t, σ.IsBoundedLinear σ' j k (P t)) (hc : Continuous fun t => σ.continuousExtension σ' j k (P t)) {t : ι → ℝ} {t₁ : ℝ}
    (ht : Tendsto t l (𝓝 t₁)) {u : ι → S} {v : S} (h : ConvergesAtLevel σ l j u v) :
    ConvergesAtLevel σ' l k (fun n => P (t n) (u n)) (P t₁ v) := by
  have := tendsto_apply_apply ((hc.tendsto t₁).comp ht) h
  have e : ∀ s w, σ'.toCompletedLevel k (P s w) = σ.continuousExtension σ' j k (P s) (σ.toCompletedLevel j w) := fun s w => (continuousExtension_toCompletedLevel σ σ' (hB s) w).symm
  unfold ConvergesAtLevel; simp only [e]; exact this

theorem convergesAtLevel_bilinear_of_continuous_family {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q : ℝ → S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hB : ∀ t, σ.IsBoundedBilinear σ' σ'' i j k (Q t))
    (hc : Continuous fun t => σ.bilinearExtension σ' σ'' i j k (Q t)) {t : ι → ℝ} {t₁ : ℝ}
    (ht : Tendsto t l (𝓝 t₁)) {u : ι → S} {v : S} (h : ConvergesAtLevel σ l i u v) {u' : ι → S'} {v' : S'}
    (h' : ConvergesAtLevel σ' l j u' v') : ConvergesAtLevel σ'' l k (fun n => Q (t n) (u n) (u' n)) (Q t₁ v v') := by
  have := tendsto_apply_apply (tendsto_apply_apply ((hc.tendsto t₁).comp ht) h) h'
  have e : ∀ s w w', σ''.toCompletedLevel k (Q s w w') = σ.bilinearExtension σ' σ'' i j k (Q s) (σ.toCompletedLevel i w) (σ'.toCompletedLevel j w') :=
    fun s w w' => (bilinearExtension_toCompletedLevel σ σ' σ'' (hB s) w w').symm
  unfold ConvergesAtLevel; simp only [e]; exact this

theorem convergesAtLevel_bilinear_of_isBoundedBilinear {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hB : σ.IsBoundedBilinear σ' σ'' i j k Q) {u : ι → S} {v : S} (h : ConvergesAtLevel σ l i u v)
    {u' : ι → S'} {v' : S'} (h' : ConvergesAtLevel σ' l j u' v') : ConvergesAtLevel σ'' l k (fun n => Q (u n) (u' n)) (Q v v') :=
  convergesAtLevel_bilinear_of_continuous_family (Q := fun _ => Q) (fun _ => hB) continuous_const (t := fun _ => (0 : ℝ)) tendsto_const_nhds h h'

theorem convergesAtLevel_map_of_isSmoothExtension {σ : InnerProductScale S} {σ' : InnerProductScale S'} {m : ℕ} {F : ℝ → S → S'} {f : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m}
    (hf : σ.IsSmoothExtension σ' m F f) {t : ι → ℝ} {t₁ : ℝ} (ht : Tendsto t l (𝓝 t₁)) {u : ι → S} {v : S}
    (h : ConvergesAtLevel σ l m u v) : ConvergesAtLevel σ' l m (fun n => F (t n) (u n)) (F t₁ v) := by
  have := (hf.1.continuous.tendsto (t₁, σ.toCompletedLevel m v)).comp (ht.prodMk_nhds h)
  unfold ConvergesAtLevel; simp only [← hf.2]; exact this

theorem convergesAtLevel_comp_of_continuous {σ : InnerProductScale S} {k : ℕ} {f : ℝ → S} (hc : Continuous fun t => σ.toCompletedLevel k (f t)) {t : ι → ℝ}
    {t₁ : ℝ} (ht : Tendsto t l (𝓝 t₁)) : ConvergesAtLevel σ l k (fun n => f (t n)) (f t₁) :=
  (hc.tendsto t₁).comp ht

theorem convergesAtLevel_congr {σ : InnerProductScale S} {k : ℕ} {u u' : ι → S} {v : S} (h : ConvergesAtLevel σ l k u v) (e : ∀ᶠ n in l, u n = u' n) :
    ConvergesAtLevel σ l k u' v := by
  unfold ConvergesAtLevel at *; exact h.congr' (e.mono fun n hn => by rw [hn])

theorem isSmoothExtension_smoothExtension {σX : InnerProductScale S} {σ : InnerProductScale S'} {m : ℕ} {F : ℝ → S → S'}
    (hF : σX.ExtendsSmoothly σ F) (hm : 8 ≤ m) : σX.IsSmoothExtension σ m F (σX.smoothExtension σ m F) := by
  have h := hF m hm
  unfold InnerProductScale.smoothExtension
  rw [dif_pos h]
  exact h.choose_spec

theorem continuousExtension_comp_inclusion {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k j' k' : ℕ} {P : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' j k P) (hP' : σ.IsBoundedLinear σ' j' k' P) (hj : j' ≤ j) (hk : k' ≤ k) :
    σ.continuousExtension σ' j' k' P ∘L σ.inclusion j j' = σ'.inclusion k k' ∘L σ.continuousExtension σ' j k P := by
  have h := (denseRange_toCompletedLevel σ j).equalizer (g := ⇑(σ.continuousExtension σ' j' k' P ∘L σ.inclusion j j'))
    (h := ⇑(σ'.inclusion k k' ∘L σ.continuousExtension σ' j k P)) (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) ?_
  · exact ContinuousLinearMap.ext (congrFun h)
  funext u
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp', inclusion_toCompletedLevel σ hj, continuousExtension_toCompletedLevel σ σ' hP',
    continuousExtension_toCompletedLevel σ σ' hP, inclusion_toCompletedLevel σ' hk]

end
end LevelwiseConvergence
end MonopoleEquations
