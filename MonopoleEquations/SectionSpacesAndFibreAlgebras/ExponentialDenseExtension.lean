import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExponentialIntertwining
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace AtlasGaugeGroupExponential

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections) (m : ℕ)

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) : DenseRange (σ.toCompletedLevel m) := (hE _ σ _ σ m m).2.2.1

theorem eval_bilinearExtension (hE : ContinuousExtensionProperties) (ev : Fin 𝒜.numCharts → RealFourSpace → σ.CompletedLevel m →L[ℝ] W)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (σ.toCompletedLevel m u) = u.1 a x)
    (mul : κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] κ.smoothSections) (L : W →L[ℝ] W →L[ℝ] W)
    (hmul : ∀ g h a, ∀ x ∈ 𝒜.chartTarget a, (mul g h).1 a x = L (g.1 a x) (h.1 a x))
    (hb : σ.IsBoundedBilinear σ σ m m m mul) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) (y z : σ.CompletedLevel m) :
    ev a x (σ.bilinearExtension σ σ m m m mul y z) = L (ev a x y) (ev a x z) :=
  map_bilinear_of_denseRange (σ.toCompletedLevel m) (denseRange_toCompletedLevel σ m hE) (ev a x) _ L (fun u v => by
    rw [((hE _ σ _ σ m m).2.2.2.2.2.2.2.2.2.2.2 _ σ m).2.1 mul hb u v]
    simp only [hev a x hx]
    exact hmul u v a x hx) y z

theorem eval_exp_bilinearExtension (hE : ContinuousExtensionProperties) (ev : Fin 𝒜.numCharts → RealFourSpace → σ.CompletedLevel m →L[ℝ] W)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (σ.toCompletedLevel m u) = u.1 a x)
    (mul : κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] κ.smoothSections) (L : W →L[ℝ] W →L[ℝ] W)
    (hmul : ∀ g h a, ∀ x ∈ 𝒜.chartTarget a, (mul g h).1 a x = L (g.1 a x) (h.1 a x))
    (hb : σ.IsBoundedBilinear σ σ m m m mul) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) (η y : σ.CompletedLevel m) :
    ev a x (NormedSpace.exp (σ.bilinearExtension σ σ m m m mul η) y) =
      NormedSpace.exp (L (ev a x η)) (ev a x y) :=
  map_exp_apply_of_intertwine (ev a x) _ _ (fun z => eval_bilinearExtension σ m hE ev hev mul L hmul hb a x hx η z) y

theorem exists_smoothSection_of_eval_eq (hE : ContinuousExtensionProperties) (ev : Fin 𝒜.numCharts → RealFourSpace → σ.CompletedLevel m →L[ℝ] W)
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
      ext_of_denseRange (σ.toCompletedLevel m) (denseRange_toCompletedLevel σ m hE) _ _ (fun u => by
        rw [ContinuousLinearMap.comp_apply, hev a x hxa, hev b _ hxb]
        exact (show κ.IsSmoothSection u.1 ∧ _ from u.2).1.2 a b x hx)
    rw [← hy a x hxa, ← hy b _ hxb, key, ContinuousLinearMap.comp_apply]
  obtain ⟨u, hu⟩ := hMk f ⟨hf, hsec⟩
  refine ⟨u, hu, sub_eq_zero.1 (hinj _ fun a x hx => ?_)⟩
  rw [map_sub, hev a x hx, hy a x hx, hu a hx, sub_self]

theorem isClosed_setOf_forall_eval_mem (ev : Fin 𝒜.numCharts → RealFourSpace → σ.CompletedLevel m →L[ℝ] W) (K : Set W) (hK : IsClosed K) :
    IsClosed {y : σ.CompletedLevel m | ∀ a, ∀ x ∈ 𝒜.chartTarget a, ev a x y ∈ K} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun x => isClosed_iInter fun _ =>
    hK.preimage (ev a x).continuous

theorem mem_range_continuousExtension_of_eval_fixed (hE : ContinuousExtensionProperties) {S' : Type} [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S')
    (ev : Fin 𝒜.numCharts → RealFourSpace → σ.CompletedLevel m →L[ℝ] W)
    (hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ u, ev a x (σ.toCompletedLevel m u) = u.1 a x)
    (hinj : ∀ y, (∀ a, ∀ x ∈ 𝒜.chartTarget a, ev a x y = 0) → y = 0)
    (j : S' →ₗ[ℝ] κ.smoothSections) (jl : κ.smoothSections →ₗ[ℝ] S') (hj : σ'.IsBoundedLinear σ m m j) (hjl : σ.IsBoundedLinear σ' m m jl)
    (Φ : W →L[ℝ] W) (hΦ : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (j (jl u)).1 a x = Φ (u.1 a x))
    (η : σ.CompletedLevel m) (hη : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ev a x η = Φ (ev a x η)) :
    η ∈ Set.range (σ'.continuousExtension σ m m j) := by
  have key : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      ev a x ∘L (σ'.continuousExtension σ m m j ∘L σ.continuousExtension σ' m m jl) = Φ ∘L ev a x := by
    intro a x hx
    refine ext_of_denseRange (σ.toCompletedLevel m) (denseRange_toCompletedLevel σ m hE) _ _ fun u => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [(hE _ σ _ σ' m m).2.2.2.2.2.2.2.1 jl hjl u, (hE _ σ' _ σ m m).2.2.2.2.2.2.2.1 j hj (jl u),
      hev a x hx, hev a x hx, hΦ u a x hx]
  refine ⟨σ.continuousExtension σ' m m jl η, (sub_eq_zero.1 (hinj _ fun a x hx => ?_)).symm⟩
  have h := congrArg (fun T : σ.CompletedLevel m →L[ℝ] W => T η) (key a x hx)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [map_sub, h, ← hη a x hx, sub_self]
end
end AtlasGaugeGroupExponential
end MonopoleEquations
