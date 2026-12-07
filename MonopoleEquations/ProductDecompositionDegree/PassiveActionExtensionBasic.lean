import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PassiveActionComplexLinearity

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} (u v : κ.smoothSections) (h : 𝒜.EqOnTargets u.1 v.1) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem apply_chartIndex_mem_chartTarget (p : X) : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) :=
  (𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec

theorem integral_congr_of_eqOn [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) {f g : 𝒜.LocalFamily ℝ} (h : 𝒜.EqOnTargets f g) :
    G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral
  congr 1
  funext p
  exact h _ (apply_chartIndex_mem_chartTarget p)

theorem extendsLocalOperator_comp {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} {σ : InnerProductScale κ.smoothSections}
    {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} {i j k : ℕ} {f : 𝒜.LocalFamily W → 𝒜.LocalFamily W'}
    {f' : 𝒜.LocalFamily W' → 𝒜.LocalFamily W''} {T : σ.CompletedLevel i → σ'.CompletedLevel j} {T' : σ'.CompletedLevel j → σ''.CompletedLevel k}
    (hT : ExtendsLocalOperator σ σ' i j f T) (hT' : ExtendsLocalOperator σ' σ'' j k f' T')
    (hf' : ∀ u v, 𝒜.EqOnTargets u v → 𝒜.EqOnTargets (f' u) (f' v)) : ExtendsLocalOperator σ σ'' i k (fun u => f' (f u)) (fun x => T' (T x)) := by
  intro u
  obtain ⟨v, hv, hTv⟩ := hT u
  obtain ⟨w, hw, hTw⟩ := hT' v
  refine ⟨w, fun a x hx => (hw a hx).trans (hf' _ _ hv a hx), ?_⟩
  show T' (T (σ.toCompletedLevel i u)) = _
  rw [hTv, hTw]

theorem eq_of_extendsLocalOperator [Fact ContinuousExtensionProperties] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    {j k : ℕ} {f f' : 𝒜.LocalFamily W → 𝒜.LocalFamily W'} {T T' : σ.CompletedLevel j → σ'.CompletedLevel k} (hc : Continuous T)
    (hc' : Continuous T') (hT : ExtendsLocalOperator σ σ' j k f T) (hT' : ExtendsLocalOperator σ σ' j k f' T')
    (hf : ∀ u : κ.smoothSections, 𝒜.EqOnTargets (f u.1) (f' u.1)) : T = T' := by
  have hE := (Fact.out : ContinuousExtensionProperties) κ.smoothSections σ κ.smoothSections σ j j
  refine hE.2.2.1.equalizer hc hc' ?_
  funext u
  obtain ⟨v, hv, hTv⟩ := hT u
  obtain ⟨v', hv', hTv'⟩ := hT' u
  show T (σ.toCompletedLevel j u) = T' (σ.toCompletedLevel j u)
  rw [hTv, hTv', smoothSections_ext v v' fun a x hx => (hv a hx).trans ((hf u a hx).trans (hv' a hx).symm)]

theorem apply_eq_of_range_eq_closure {H Γ A Z : Type} [TopologicalSpace H] [TopologicalSpace Z] [T2Space Z]
    (ι : A → H) (G : Set A) (val : Γ → H) (hr : range val = closure (ι '' G))
    (φ ψ : H → Z) (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ w ∈ G, φ (ι w) = ψ (ι w)) (γ : Γ) :
    φ (val γ) = ψ (val γ) := by
  have hm : val γ ∈ closure (ι '' G) := hr ▸ mem_range_self γ
  have hs : ι '' G ⊆ {x | φ x = ψ x} := by
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  exact closure_minimal hs (isClosed_eq hφ hψ) hm

end

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']
theorem denseRange_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1
theorem injective_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1
theorem extend_apply_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u
theorem extendBilinear_apply_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v
end
section
variable {HA HX HT Hs X₁ Xb : Type} [NormedAddCommGroup HA] [NormedSpace ℝ HA] [NormedAddCommGroup HX]
  [NormedSpace ℝ HX] [NormedAddCommGroup HT] [NormedSpace ℝ HT] [NormedAddCommGroup Hs] [NormedSpace ℝ Hs]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]
theorem continuous_thirdComponent_conj (Ya : HX ≃L[ℝ] (X₁ × Xb × Hs)) (L : HX →L[ℝ] HX) :
    Continuous fun x : Hs => (Ya (L (Ya.symm (0, 0, x)))).2.2 :=
  continuous_snd.comp (continuous_snd.comp (Ya.continuous.comp (L.continuous.comp
    (Ya.symm.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))))
theorem continuous_thirdComponent_apply_left (Ya : HX ≃L[ℝ] (X₁ × Xb × Hs)) (E : HA →L[ℝ] HX →L[ℝ] HX) (z : HX) :
    Continuous fun w : HA => (Ya (E w z)).2.2 :=
  continuous_snd.comp (continuous_snd.comp (Ya.continuous.comp (E.continuous.clm_apply continuous_const)))
theorem invariant_affineAction_of_range_eq_closure {SA SX Γ : Type} (ιA : SA → HA) (ιX : SX → HX) (hd : DenseRange ιX) (Gs : Set SA)
    (val : Γ → HA) (hr : range val = closure (ιA '' Gs)) (E : HA →L[ℝ] HX →L[ℝ] HX) (Nb : HA →L[ℝ] HT)
    (Bb : HT →L[ℝ] HA →L[ℝ] HX) (N : HX → ℝ) (hN : Continuous N)
    (hsm : ∀ w ∈ Gs, ∀ u, N (E (ιA w) (ιX u) + Bb (Nb (ιA w)) (ιA w)) = N (ιX u)) (γ : Γ) (y : HX) :
    N (E (val γ) y + Bb (Nb (val γ)) (val γ)) = N y := by
  refine apply_eq_of_range_eq_closure ιA Gs val hr (fun w => N (E w y + Bb (Nb w) w)) (fun _ => N y) ?_ continuous_const ?_ γ
  · exact hN.comp ((E.continuous.clm_apply continuous_const).add
      ((Bb.continuous.comp Nb.continuous).clm_apply continuous_id))
  · intro w hw
    have := hd.equalizer (g := fun y => N (E (ιA w) y + Bb (Nb (ιA w)) (ιA w))) (h := N)
      (hN.comp ((E (ιA w)).continuous.add continuous_const)) hN (funext fun u => hsm w hw u)
    exact congrFun this y
end
end PassiveActionComplexLinearity
end MonopoleEquations
