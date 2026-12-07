import MonopoleEquations.LinearizationLimits.ExtendedLinearizationOrthogonalSum
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedLinearizationAssembly

theorem directionalDeriv_fst {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) {f : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) : e.directionalDeriv i (fun y => (f y).fst) x = (e.directionalDeriv i f x).fst := by
  unfold Frame.directionalDeriv
  have h := ((orthogonalSumFst W W').hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have e1 : (fun y => (f y).fst) = (orthogonalSumFst W W') ∘ f := rfl
  rw [e1, h]; rfl

theorem directionalDeriv_snd {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (e : Frame) {f : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) : e.directionalDeriv i (fun y => (f y).snd) x = (e.directionalDeriv i f x).snd := by
  unfold Frame.directionalDeriv
  have h := ((orthogonalSumSnd W W').hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have e1 : (fun y => (f y).snd) = (orthogonalSumSnd W W') ∘ f := rfl
  rw [e1, h]; rfl

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {W1 W2 W1' W2' : Type} [NormedAddCommGroup W1] [InnerProductSpace ℝ W1] [FiniteDimensional ℝ W1]
  [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [FiniteDimensional ℝ W2]
  [NormedAddCommGroup W1'] [InnerProductSpace ℝ W1'] [FiniteDimensional ℝ W1']
  [NormedAddCommGroup W2'] [InnerProductSpace ℝ W2'] [FiniteDimensional ℝ W2']
  {κ1 : TransitionCocycle 𝒜 W1} {κ2 : TransitionCocycle 𝒜 W2} {κ1' : TransitionCocycle 𝒜 W1'} {κ2' : TransitionCocycle 𝒜 W2'}

theorem differentiableAt_smoothSections {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    (u : κ.smoothSections) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : DifferentiableAt ℝ (u.1 a) x :=
  ((u.2.1.1 a).differentiableOn (by simp)).differentiableAt ((𝒜.chart a).open_target.mem_nhds hx)

variable (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜)

def sumSectionsFst : (κ1.orthogonalSum κ2).smoothSections →ₗ[ℝ] κ1.smoothSections where
  toFun s := ⟨fun a x => (s.1 a x).fst, isSmoothSection_fst hCA G s.2.1, fun a x hx => by
    show (s.1 a x).fst = 0; rw [s.2.2 a x hx]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sumSectionsSnd : (κ1.orthogonalSum κ2).smoothSections →ₗ[ℝ] κ2.smoothSections where
  toFun s := ⟨fun a x => (s.1 a x).snd, isSmoothSection_snd hCA G s.2.1, fun a x hx => by
    show (s.1 a x).snd = 0; rw [s.2.2 a x hx]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sumSectionsInl : κ1.smoothSections →ₗ[ℝ] (κ1.orthogonalSum κ2).smoothSections where
  toFun s := ⟨fun a x => orthogonalSumMk (s.1 a x) 0, isSmoothSection_orthogonalSumMk hCA G s.2.1 (isSmoothSection_zero hCA G),
    fun a x hx => by show orthogonalSumMk (s.1 a x) 0 = 0; rw [s.2.2 a x hx]; rfl⟩
  map_add' s t := by
    apply Subtype.ext; funext a x
    show orthogonalSumMk (s.1 a x + t.1 a x) (0 : W2) = orthogonalSumMk (s.1 a x) 0 + orthogonalSumMk (t.1 a x) 0
    rw [orthogonalSumMk_add, add_zero]
  map_smul' c s := by
    apply Subtype.ext; funext a x
    show orthogonalSumMk (c • s.1 a x) (0 : W2) = c • orthogonalSumMk (s.1 a x) 0
    rw [smul_orthogonalSumMk, smul_zero]

def sumSectionsInr : κ2.smoothSections →ₗ[ℝ] (κ1.orthogonalSum κ2).smoothSections where
  toFun s := ⟨fun a x => orthogonalSumMk 0 (s.1 a x), isSmoothSection_orthogonalSumMk hCA G (isSmoothSection_zero hCA G) s.2.1,
    fun a x hx => by show orthogonalSumMk 0 (s.1 a x) = 0; rw [s.2.2 a x hx]; rfl⟩
  map_add' s t := by
    apply Subtype.ext; funext a x
    show orthogonalSumMk (0 : W1) (s.1 a x + t.1 a x) = orthogonalSumMk 0 (s.1 a x) + orthogonalSumMk 0 (t.1 a x)
    rw [orthogonalSumMk_add, add_zero]
  map_smul' c s := by
    apply Subtype.ext; funext a x
    show orthogonalSumMk (0 : W1) (c • s.1 a x) = c • orthogonalSumMk 0 (s.1 a x)
    rw [smul_orthogonalSumMk, smul_zero]

def directSumMap (P1 : κ1.smoothSections →ₗ[ℝ] κ1'.smoothSections) (Q₂ : κ2.smoothSections →ₗ[ℝ] κ2'.smoothSections) :
    (κ1.orthogonalSum κ2).smoothSections →ₗ[ℝ] (κ1'.orthogonalSum κ2').smoothSections :=
  sumSectionsInl hCA G ∘ₗ P1 ∘ₗ sumSectionsFst hCA G + sumSectionsInr hCA G ∘ₗ Q₂ ∘ₗ sumSectionsSnd hCA G

theorem sumSectionsFst_apply (s : (κ1.orthogonalSum κ2).smoothSections) : (sumSectionsFst (κ2 := κ2) hCA G s).1 = fun a x => (s.1 a x).fst := rfl
theorem sumSectionsSnd_apply (s : (κ1.orthogonalSum κ2).smoothSections) : (sumSectionsSnd (κ1 := κ1) hCA G s).1 = fun a x => (s.1 a x).snd := rfl

theorem directSumMap_apply (P1 : κ1.smoothSections →ₗ[ℝ] κ1'.smoothSections) (Q₂ : κ2.smoothSections →ₗ[ℝ] κ2'.smoothSections) (s : (κ1.orthogonalSum κ2).smoothSections)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    (directSumMap hCA G P1 Q₂ s).1 a x = orthogonalSumMk ((P1 (sumSectionsFst hCA G s)).1 a x) ((Q₂ (sumSectionsSnd hCA G s)).1 a x) := by
  show orthogonalSumMk _ (0 : W2') + orthogonalSumMk (0 : W1') _ = _
  rw [orthogonalSumMk_add, add_zero, zero_add]; rfl

theorem isAnticommutingSymbolOp_directSumMap {P1 : κ1.smoothSections →ₗ[ℝ] κ1'.smoothSections} {Q₂ : κ2.smoothSections →ₗ[ℝ] κ2'.smoothSections} (h1 : IsAnticommutingSymbolOp G P1)
    (h2 : IsAnticommutingSymbolOp G Q₂) : IsAnticommutingSymbolOp G (directSumMap hCA G P1 Q₂) := by
  obtain ⟨γ1, B1, hB1, hc1, hf1⟩ := h1
  obtain ⟨γ2, B2, hB2, hc2, hf2⟩ := h2
  refine ⟨fun i => orthogonalSumProd (γ1 i ∘L orthogonalSumFst W1 W2) (γ2 i ∘L orthogonalSumSnd W1 W2),
    fun a x => orthogonalSumProd (B1 a x ∘L orthogonalSumFst W1 W2) (B2 a x ∘L orthogonalSumSnd W1 W2), fun a => ?_, fun i j v w => ?_,
    fun s a x hx => ?_⟩
  · exact contDiffOn_orthogonalSumProd ((hB1 a).clm_comp contDiffOn_const) ((hB2 a).clm_comp contDiffOn_const)
  · simp only [orthogonalSumProd_apply, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply, orthogonalSumSnd_apply, inner_orthogonalSumMk]
    have e1 := hc1 i j v.fst w.fst
    have e2 := hc2 i j v.snd w.snd
    rw [inner_orthogonalSum_eq v w]
    split_ifs at e1 e2 ⊢ <;> linarith
  · rw [directSumMap_apply, hf1 _ a x hx, hf2 _ a x hx, sumSectionsFst_apply, sumSectionsSnd_apply]
    have hd := differentiableAt_smoothSections s hx
    simp only [directionalDeriv_fst _ hd, directionalDeriv_snd _ hd, orthogonalSumProd_apply, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply,
      orthogonalSumSnd_apply, sum_orthogonalSumMk, orthogonalSumMk_add]

variable [MeasurableSpace X] [BorelSpace X]

def IsFormalAdjoint {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections)
    (Ps : κ'.smoothSections →ₗ[ℝ] κ.smoothSections) : Prop :=
  ∀ u v, G.integral (fun a x => ⟪(P u).1 a x, v.1 a x⟫) = G.integral (fun a x => ⟪u.1 a x, (Ps v).1 a x⟫)

theorem integral_inner_add_inner (hCA : HasSmoothSectionCalculus) (hMA : IntegralPropertiesHold) {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {u v : 𝒜.LocalFamily W} {u' v' : 𝒜.LocalFamily W'}
    (hu : κ.IsSmoothSection u) (hv : κ.IsSmoothSection v) (hu' : κ'.IsSmoothSection u') (hv' : κ'.IsSmoothSection v') :
    G.integral (fun a x => ⟪u a x, v a x⟫ + ⟪u' a x, v' a x⟫) =
      G.integral (fun a x => ⟪u a x, v a x⟫) + G.integral (fun a x => ⟪u' a x, v' a x⟫) :=
  (hMA G).integral_add ((hCA G κ κ).isSmooth_inner hκ hu hv).1 ((hCA G κ' κ').isSmooth_inner hκ' hu' hv').1

theorem isFormalAdjoint_directSumMap (hMA : IntegralPropertiesHold) (h1v : κ1.IsOrthogonalCocycle) (h2v : κ2.IsOrthogonalCocycle) (h1v' : κ1'.IsOrthogonalCocycle) (h2v' : κ2'.IsOrthogonalCocycle)
    {P1 : κ1.smoothSections →ₗ[ℝ] κ1'.smoothSections} {Q₂ : κ2.smoothSections →ₗ[ℝ] κ2'.smoothSections} {P1s : κ1'.smoothSections →ₗ[ℝ] κ1.smoothSections}
    {P2s : κ2'.smoothSections →ₗ[ℝ] κ2.smoothSections} (h1 : IsFormalAdjoint G P1 P1s) (h2 : IsFormalAdjoint G Q₂ P2s) :
    IsFormalAdjoint G (directSumMap hCA G P1 Q₂) (directSumMap hCA G P1s P2s) := by
  intro u v
  have e1 : (fun a x => ⟪(directSumMap hCA G P1 Q₂ u).1 a x, v.1 a x⟫) = fun a x =>
      ⟪(P1 (sumSectionsFst hCA G u)).1 a x, (sumSectionsFst hCA G v).1 a x⟫ + ⟪(Q₂ (sumSectionsSnd hCA G u)).1 a x, (sumSectionsSnd hCA G v).1 a x⟫ := by
    funext a x; rw [directSumMap_apply, inner_orthogonalSum_eq]; rfl
  have e2 : (fun a x => ⟪u.1 a x, (directSumMap hCA G P1s P2s v).1 a x⟫) = fun a x =>
      ⟪(sumSectionsFst hCA G u).1 a x, (P1s (sumSectionsFst hCA G v)).1 a x⟫ + ⟪(sumSectionsSnd hCA G u).1 a x, (P2s (sumSectionsSnd hCA G v)).1 a x⟫ := by
    funext a x; rw [directSumMap_apply, inner_orthogonalSum_eq]; rfl
  rw [e1, e2, integral_inner_add_inner G hCA hMA h1v' h2v' (P1 _).2.1 (sumSectionsFst hCA G v).2.1 (Q₂ _).2.1 (sumSectionsSnd hCA G v).2.1,
    integral_inner_add_inner G hCA hMA h1v h2v (sumSectionsFst hCA G u).2.1 (P1s _).2.1 (sumSectionsSnd hCA G u).2.1 (P2s _).2.1, h1, h2]
end

end ExtendedLinearizationAssembly
end MonopoleEquations
