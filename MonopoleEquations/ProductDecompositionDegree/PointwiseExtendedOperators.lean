import MonopoleEquations.ProductDecompositionDegree.CompactPerturbationFiniteIndex
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.ChiralOperatorFiniteIndex
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
  {σ'' : InnerProductScale κ''.smoothSections}

theorem smooth_of_mem_smoothSections (z : κ.smoothSections) : 𝒜.IsSmooth z.1 := (show κ.IsSmoothSection z.1 ∧ _ from z.2).1.1

theorem exists_smoothSection_operator_of_extendsPointwise (hE : ContinuousExtensionProperties) (β : W →L[ℝ] W' →L[ℝ] W'')
    (T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7)
    (hT : ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) (fun x y => T x y)) (z : κ.smoothSections) :
    ∃ Pz : κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (Pz u).1 a x = β (z.1 a x) (u.1 a x)) ∧
      ∀ u, T (σ.toCompletedLevel (7 + 1) z) (σ'.toCompletedLevel (7 + 1) u) = σ''.toCompletedLevel 7 (Pz u) := by
  choose f hf using fun u => hT z u
  have hf2 : ∀ u, T (σ.toCompletedLevel (7 + 1) z) (σ'.toCompletedLevel (7 + 1) u) = σ''.toCompletedLevel 7 (f u) := fun u => (hf u).2
  have inj : Function.Injective (σ''.toCompletedLevel 7) := (hE κ''.smoothSections σ'' κ''.smoothSections σ'' 7 7).2.2.2.1
  refine ⟨{ toFun := f, map_add' := fun u u' => inj ?_, map_smul' := fun c u => inj ?_ },
    fun u a x hx => (hf u).1 a x hx, hf2⟩
  · rw [map_add (σ''.toCompletedLevel 7), ← hf2 u, ← hf2 u', ← hf2 (u + u'), map_add (σ'.toCompletedLevel (7 + 1)), map_add]
  · rw [RingHom.id_apply, map_smul (σ''.toCompletedLevel 7), ← hf2 u, ← hf2 (c • u), map_smul (σ'.toCompletedLevel (7 + 1)), map_smul]

theorem extendsPointwiseBinaryMap_flip {β : W →L[ℝ] W' →L[ℝ] W''} {i j k : ℕ} {T : σ.CompletedLevel i →L[ℝ] σ'.CompletedLevel j →L[ℝ] σ''.CompletedLevel k}
    (hT : ExtendsPointwiseBinaryMap σ σ' σ'' i j k (fun v w => β v w) (fun x y => T x y)) :
    ExtendsPointwiseBinaryMap σ' σ σ'' j i k (fun w v => β.flip w v) (fun y x => T.flip y x) := fun u' u => by
  obtain ⟨v, hv, hT'⟩ := hT u u'
  exact ⟨v, fun a x hx => by simpa using hv a x hx, by simpa using hT'⟩

theorem isFiniteRankLimit_apply_smooth_of_extendsPointwise (hE : ContinuousExtensionProperties) (hI : InclusionProperties) (hC : ApproximableIsClosedIdeal) (hD : CoordinateScaleDifferentialBounds) (hR : CoordinateScaleCompactInjective)
    (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle) (hσ' : IsEquivalentToCoordinateNorm σ') (hσ'' : IsEquivalentToCoordinateNorm σ'') (β : W →L[ℝ] W' →L[ℝ] W'')
    (T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7)
    (hT : ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) (fun x y => T x y)) (z : κ.smoothSections) :
    IsFiniteRankLimit (T (σ.toCompletedLevel (7 + 1) z)) := by
  obtain ⟨Pz, hP, hPeq⟩ := exists_smoothSection_operator_of_extendsPointwise hE β T hT z
  have hd0 : IsZerothOrderDiffOp Pz := ⟨fun a x => β (z.1 a x),
    fun a => β.contDiff.comp_contDiffOn (smooth_of_mem_smoothSections z a), fun u a x hx => hP u a x hx⟩
  have hB : σ'.IsBoundedLinear σ'' 7 7 Pz := ((hD X 𝒜 W' κ' hκ' W'' κ'' hκ'' σ' σ'' hσ' hσ'' Pz 7).2.1 hd0)
  have hRel := (hR X 𝒜 W' κ' hκ' σ' hσ').1
  have hinc : IsFiniteRankLimit (σ'.inclusion (7 + 1) 7) := (hI κ'.smoothSections σ').2.1 hRel (7 + 1) 7 (by norm_num)
  have heq : T (σ.toCompletedLevel (7 + 1) z) = σ'.continuousExtension σ'' 7 7 Pz ∘L σ'.inclusion (7 + 1) 7 := by
    refine continuousLinearMap_eq_of_denseRange (hE κ'.smoothSections σ' κ'.smoothSections σ' (7 + 1) (7 + 1)).2.2.1 fun u => ?_
    rw [hPeq, ContinuousLinearMap.comp_apply,
      ((hE κ'.smoothSections σ' κ'.smoothSections σ' (7 + 1) 7).2.2.2.2.2.1 (by norm_num)).1 u,
      (hE κ'.smoothSections σ' κ''.smoothSections σ'' 7 7).2.2.2.2.2.2.2.1 Pz hB u]
  rw [heq]; exact isCompactOperator_comp_left hC _ hinc

theorem isFiniteRankLimit_apply_and_flip_of_extendsPointwise (hE : ContinuousExtensionProperties) (hI : InclusionProperties) (hC : ApproximableIsClosedIdeal) (hD : CoordinateScaleDifferentialBounds) (hR : CoordinateScaleCompactInjective)
    (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle) (hσ : IsEquivalentToCoordinateNorm σ) (hσ' : IsEquivalentToCoordinateNorm σ') (hσ'' : IsEquivalentToCoordinateNorm σ'')
    (β : W →L[ℝ] W' →L[ℝ] W'') (T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7)
    (hT : ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) (fun x y => T x y)) :
    (∀ z, IsFiniteRankLimit (T z)) ∧ ∀ y, IsFiniteRankLimit (T.flip y) :=
  ⟨isFiniteRankLimit_of_denseRange hC (hE κ.smoothSections σ κ.smoothSections σ (7 + 1) (7 + 1)).2.2.1 T.continuous
      (isFiniteRankLimit_apply_smooth_of_extendsPointwise hE hI hC hD hR hκ' hκ'' hσ' hσ'' β T hT),
    isFiniteRankLimit_of_denseRange hC (hE κ'.smoothSections σ' κ'.smoothSections σ' (7 + 1) (7 + 1)).2.2.1 T.flip.continuous
      (isFiniteRankLimit_apply_smooth_of_extendsPointwise hE hI hC hD hR hκ hκ'' hσ hσ'' β.flip T.flip (extendsPointwiseBinaryMap_flip hT))⟩

theorem apply_comp_comm_of_extendsPointwiseBinaryMap (hE : ContinuousExtensionProperties) (hM : LocalOperatorsExist) (hκ'' : κ''.IsOrthogonalCocycle) (β : W →L[ℝ] W' →L[ℝ] W'')
    (T : σ.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7)
    (hT : ExtendsPointwiseBinaryMap σ σ' σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) (fun x y => T x y))
    (L₁ : W' →L[ℝ] W') (L₂ : W'' →L[ℝ] W'') (J₁ : σ'.CompletedLevel (7 + 1) →L[ℝ] σ'.CompletedLevel (7 + 1))
    (J₂ : σ''.CompletedLevel 7 →L[ℝ] σ''.CompletedLevel 7) (hJ₁ : ExtendsFibreMap σ' σ' (7 + 1) (7 + 1) L₁ J₁) (hJ₂ : ExtendsFibreMap σ'' σ'' 7 7 L₂ J₂)
    (hβ : ∀ v w, β v (L₁ w) = L₂ (β v w)) (z) : T z ∘L J₁ = J₂ ∘L T z := by
  have uq := (hM X 𝒜 W'' κ'' hκ'' W'' κ'' hκ'').1
  have hsm : ∀ z : κ.smoothSections, T (σ.toCompletedLevel (7 + 1) z) ∘L J₁ = J₂ ∘L T (σ.toCompletedLevel (7 + 1) z) := fun z =>
    continuousLinearMap_eq_of_denseRange (hE κ'.smoothSections σ' κ'.smoothSections σ' (7 + 1) (7 + 1)).2.2.1 fun u => by
      obtain ⟨v₁, hv₁, e₁⟩ := hJ₁ u
      obtain ⟨w₁, hw₁, f₁⟩ := hT z v₁
      obtain ⟨w, hw, f⟩ := hT z u
      obtain ⟨w₂, hw₂, e₂⟩ := hJ₂ w
      beta_reduce at f₁ f hw₁ hw
      simp only [ContinuousLinearMap.comp_apply]
      rw [e₁, f₁, f, e₂]
      congr 1
      refine uq _ _ fun a x hx => ?_
      have h1 : v₁.1 a x = L₁ (u.1 a x) := hv₁ a hx
      have h2 : w₂.1 a x = L₂ (w.1 a x) := hw₂ a hx
      rw [hw₁ a x hx, h2, hw a x hx, h1, hβ]
  have hcl : IsClosed {z | T z ∘L J₁ = J₂ ∘L T z} :=
    isClosed_eq (T.continuous.clm_comp continuous_const) (continuous_const.clm_comp T.continuous)
  exact (hE κ.smoothSections σ κ.smoothSections σ (7 + 1) (7 + 1)).2.2.1.induction_on (p := fun z => T z ∘L J₁ = J₂ ∘L T z) z hcl hsm
end
end MonopoleEquations.ChiralOperatorFiniteIndex
