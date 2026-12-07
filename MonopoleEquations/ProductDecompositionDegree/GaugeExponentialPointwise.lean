import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeExponential
section
variable {H W : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem comp_pow_eq_pow_comp (e : H →L[ℝ] W) (A : H →L[ℝ] H) (B : W →L[ℝ] W) (h : e ∘L A = B ∘L e)
    (n : ℕ) : e ∘L (A ^ n) = (B ^ n) ∘L e := by
  induction n with
  | zero => ext y; simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, ih,
      ContinuousLinearMap.comp_assoc]

theorem comp_exp_eq_exp_comp (e : H →L[ℝ] W) (A : H →L[ℝ] H) (B : W →L[ℝ] W) (h : e ∘L A = B ∘L e) :
    e ∘L NormedSpace.exp A = NormedSpace.exp B ∘L e := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) A, congrFun (NormedSpace.exp_eq_tsum ℝ) B]
  have hA := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  have hB := NormedSpace.expSeries_summable' (𝕂 := ℝ) B
  have h1 := (ContinuousLinearMap.compL ℝ H H W e).map_tsum hA
  have h2 := ((ContinuousLinearMap.compL ℝ H W W).flip e).map_tsum hB
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] at h1 h2
  rw [h1, h2]
  congr 1
  funext n
  rw [ContinuousLinearMap.comp_smul, comp_pow_eq_pow_comp e A B h n, ContinuousLinearMap.smul_comp]

theorem map_exp_apply_eq_exp_apply (e : H →L[ℝ] W) (A : H →L[ℝ] H) (B : W →L[ℝ] W)
    (h : ∀ y, e (A y) = B (e y)) (y : H) : e (NormedSpace.exp A y) = NormedSpace.exp B (e y) := by
  have h' : e ∘L A = B ∘L e := ContinuousLinearMap.ext h
  exact congrArg (fun T : H →L[ℝ] W => T y) (comp_exp_eq_exp_comp e A B h')
end

section
variable {S H W : Type} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem ext_of_denseRange_linearMap (ι : S →ₗ[ℝ] H) (hι : DenseRange ι) (f g : H →L[ℝ] W)
    (h : ∀ u, f (ι u) = g (ι u)) : f = g :=
  ContinuousLinearMap.ext fun y =>
    hι.induction_on (p := fun y => f y = g y) y (isClosed_eq f.continuous g.continuous) h

theorem map_bilinear_of_denseRange (ι : S →ₗ[ℝ] H) (hι : DenseRange ι) (e : H →L[ℝ] W) (T : H →L[ℝ] H →L[ℝ] H)
    (L : W →L[ℝ] W →L[ℝ] W) (h : ∀ u v, e (T (ι u) (ι v)) = L (e (ι u)) (e (ι v))) (y z : H) :
    e (T y z) = L (e y) (e z) := by
  refine hι.induction_on₂ (p := fun y z => e (T y z) = L (e y) (e z)) ?_ h y z
  exact isClosed_eq (by fun_prop) (by fun_prop)
end
section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections) (m : ℕ)

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) : DenseRange (σ.toCompletedLevel m) := (hE _ σ _ σ m m).2.2.1

theorem eval_completedBilinear_eq (hE : ContinuousExtensionProperties) (ev : Fin 𝒜.numCharts → RealFourSpace → σ.CompletedLevel m →L[ℝ] W)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (σ.toCompletedLevel m u) = u.1 a x)
    (mul : κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] κ.smoothSections) (L : W →L[ℝ] W →L[ℝ] W)
    (hmul : ∀ g h a, ∀ x ∈ 𝒜.chartTarget a, (mul g h).1 a x = L (g.1 a x) (h.1 a x))
    (hb : σ.IsBoundedBilinear σ σ m m m mul) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) (y z : σ.CompletedLevel m) :
    ev a x (σ.bilinearExtension σ σ m m m mul y z) = L (ev a x y) (ev a x z) :=
  map_bilinear_of_denseRange (σ.toCompletedLevel m) (denseRange_toCompletedLevel σ m hE) (ev a x) _ L (fun u v => by
    rw [((hE _ σ _ σ m m).2.2.2.2.2.2.2.2.2.2.2 _ σ m).2.1 mul hb u v]
    simp only [hev a x hx]
    exact hmul u v a x hx) y z

theorem eval_exp_completedBilinear_eq (hE : ContinuousExtensionProperties) (ev : Fin 𝒜.numCharts → RealFourSpace → σ.CompletedLevel m →L[ℝ] W)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (σ.toCompletedLevel m u) = u.1 a x)
    (mul : κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] κ.smoothSections) (L : W →L[ℝ] W →L[ℝ] W)
    (hmul : ∀ g h a, ∀ x ∈ 𝒜.chartTarget a, (mul g h).1 a x = L (g.1 a x) (h.1 a x))
    (hb : σ.IsBoundedBilinear σ σ m m m mul) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) (η y : σ.CompletedLevel m) :
    ev a x (NormedSpace.exp (σ.bilinearExtension σ σ m m m mul η) y) =
      NormedSpace.exp (L (ev a x η)) (ev a x y) :=
  map_exp_apply_eq_exp_apply (ev a x) _ _ (fun z => eval_completedBilinear_eq σ m hE ev hev mul L hmul hb a x hx η z) y

theorem exists_smoothSection_of_eval_eq_smooth (hE : ContinuousExtensionProperties) (ev : Fin 𝒜.numCharts → RealFourSpace → σ.CompletedLevel m →L[ℝ] W)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (σ.toCompletedLevel m u) = u.1 a x)
    (hinj : ∀ y, (∀ a, ∀ x ∈ 𝒜.chartTarget a, ev a x y = 0) → y = 0)
    (hMk : ∀ f, κ.IsSmoothSection f → ∃ u : κ.smoothSections, 𝒜.EqOnTargets u.1 f)
    (f : 𝒜.LocalFamily W) (hf : 𝒜.IsSmooth f) (y : σ.CompletedLevel m) (hy : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ev a x y = f a x) :
    ∃ u : κ.smoothSections, 𝒜.EqOnTargets u.1 f ∧ σ.toCompletedLevel m u = y := by
  have hsec : κ.IsSection f := by
    intro a b x hx
    have hxa : x ∈ 𝒜.chartTarget a := hx.1
    have hxb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hx.2
    have key : ev a x = (κ a b x).comp (ev b (𝒜.transition a b x)) :=
      ext_of_denseRange_linearMap (σ.toCompletedLevel m) (denseRange_toCompletedLevel σ m hE) _ _ (fun u => by
        rw [ContinuousLinearMap.comp_apply, hev a x hxa, hev b _ hxb]
        exact (show κ.IsSmoothSection u.1 ∧ _ from u.2).1.2 a b x hx)
    rw [← hy a x hxa, ← hy b _ hxb, key, ContinuousLinearMap.comp_apply]
  obtain ⟨u, hu⟩ := hMk f ⟨hf, hsec⟩
  refine ⟨u, hu, sub_eq_zero.1 (hinj _ fun a x hx => ?_)⟩
  rw [map_sub, hev a x hx, hy a x hx, hu a hx, sub_self]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

set_option maxHeartbeats 1600000 in
theorem exists_expMap_eq_pointwise_exp [Fact PointEvaluationProperties] [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal]
    [Fact HasGaugeActionLaws] (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮) (hV : 𝒮.IsAdmissible) {J : Set ℝ} {G : Type} [Group G]
    {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G}
    {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)} (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (u : B.adjointCocycle.smoothSections) :
    ∃ w : B.fibreAlgebraCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (u.1 a x))) ∧
      NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (u.1 a x)) ∈ unitary (GaugeAmbientAlgebra r s)) ∧
      val (𝒢.expMap (𝒮.infinitesimalScale.toCompletedLevel (7 + 2) u)) = 𝒮.algebraScale.toCompletedLevel (7 + 2) w := by
  have hE : ContinuousExtensionProperties := Fact.out
  obtain ⟨-, -, -, hA, -, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨⟨L, hL⟩, -, -, -, -, -, -, -, -, -, -, -, -, htup, -, -, -⟩ :=
    (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨-, -, -, -, -, hexp, -, -⟩ := (Fact.out : FibreAlgebraGaugeGroupProperties) r s V P hP L hL
  obtain ⟨hev, -, -, hinj, -⟩ :=
    (Fact.out : PointEvaluationProperties) X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA 𝒮.algebraScale hG.algebraScale_isEquivalent (7 + 2) (by omega)
  have hMk := ((Fact.out : LocalOperatorsExist) X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA (FibreAlgebra r s V) B.fibreAlgebraCocycle hA).2.1
  have hb := (hV.mul_isTameBilinear (7 + 2) (7 + 2) (by omega) le_rfl).1
  have hGA := (@Fact.out HasGaugeActionLaws _) (𝒟.metric 0) (𝒟.coupling 0) hP
  have hgG := hGA.isGaugeTransformation_exp (show B.adjointCocycle.IsSmoothSection u.1 ∧ _ from u.2).1
  have hmul : ∀ g h a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.mul g h).1 a x = L (g.1 a x) (h.1 a x) :=
    fun g h a x hx => by rw [hG.mul_apply g h a x hx, hL]
  have hj : 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (7 + 2) (7 + 2) 𝒮.infinitesimalEmbedding (𝒮.infinitesimalScale.toCompletedLevel (7 + 2) u) = 𝒮.algebraScale.toCompletedLevel (7 + 2) (𝒮.infinitesimalEmbedding u) :=
    (hE _ 𝒮.infinitesimalScale _ 𝒮.algebraScale (7 + 2) (7 + 2)).2.2.2.2.2.2.2.1 𝒮.infinitesimalEmbedding (hV.isBoundedLinear_generatorInclusion _) u
  obtain ⟨w, hw, hι⟩ := exists_smoothSection_of_eval_eq_smooth 𝒮.algebraScale (7 + 2) hE _ hev hinj hMk
    (fun a x => P.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (u.1 a x))))
    (fun a => htup.comp_contDiffOn (hgG.smooth a)) (𝒮.expLevel (7 + 2) (𝒮.algebraScale.toCompletedLevel (7 + 2) (𝒮.infinitesimalEmbedding u)))
    (fun a x hx => by
      unfold ScaledGaugeSystem.expLevel
      rw [eval_exp_completedBilinear_eq 𝒮.algebraScale (7 + 2) hE _ hev 𝒮.mul L hmul hb a x hx, hev a x hx, hev a x hx, hG.infinitesimalInclusion_apply u a x hx,
        hG.one_apply a x hx, hexp])
  refine ⟨w, fun a x hx => ⟨hw a hx, hgG.mem_unitary a x hx⟩, ?_⟩
  rw [hR.expMap_eq_exp, hj, hι]
end
end GaugeExponential
end MonopoleEquations
