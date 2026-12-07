import MonopoleEquations.SectionSpacesAndFibreAlgebras.WeightedPerturbation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPerturbationExtension

section
variable {SX S : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem hasSmoothExtensionsInto_comp (σ : InnerProductScale SX) {κ : ℝ → SX → A} (h : σ.HasSmoothExtensionsInto κ) (φ : ℝ → A → A')
    (hφ : ContDiff ℝ ∞ fun p : ℝ × A => φ p.1 p.2) : σ.HasSmoothExtensionsInto fun t u => φ t (κ t u) := by
  intro m hm
  obtain ⟨f, hf1, hf2⟩ := h m hm
  refine ⟨fun t y => φ t (f t y), ?_, fun t u => by simp only [hf2]⟩
  exact hφ.comp (contDiff_fst.prodMk hf1)

theorem extendsSmoothly_sum (hLA : SmoothLiftCalculus) (σX : InnerProductScale SX) (σ : InnerProductScale S) {ι : Type} (s : Finset ι)
    (F : ι → ℝ → SX → S) (h : ∀ i ∈ s, σX.ExtendsSmoothly σ (F i)) :
    σX.ExtendsSmoothly σ fun t u => ∑ i ∈ s, F i t u := by
  classical
  have hL := hLA SX σX S σ S σ S σ
  induction s using Finset.induction_on with
  | empty =>
    have := hL.2.2.1 (fun _ => 0) fun k => contDiff_const
    simpa using this
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact hL.2.2.2.1 _ _ (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (E : BlockWeightedExtension V)

theorem extendsSmoothly_of_fibrewise_linear (hLA : SmoothLiftCalculus) (hCD : CoordinateScaleDifferentialBounds) (hX : B.configCocycle.IsOrthogonalCocycle) (σX σ' : InnerProductScale B.configCocycle.smoothSections) (cX : IsEquivalentToCoordinateNorm σX)
    (c' : IsEquivalentToCoordinateNorm σ') (T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (L : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V)
    (hT : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = L (u.1 a x)) : σX.ExtendsSmoothly σ' fun _ u => T u := by
  have hL := hLA _ σX _ σX _ σ' _ σ'
  have hp : σX.IsSmoothZerothOrderPath σ' fun _ => T := fun k =>
    ⟨fun _ => (hCD X 𝒜 _ B.configCocycle hX _ B.configCocycle hX σX σ' cX c' T k).2.1
      ⟨fun _ _ => L, fun _ => contDiffOn_const, hT⟩, contDiff_const⟩
  exact hL.2.2.2.2.1 (fun _ u => u) (fun _ => T) hL.2.1 hp

theorem extendsSmoothly_zerothOrderPath_comp (hLA : SmoothLiftCalculus) (σX σ' : InnerProductScale B.configCocycle.smoothSections) (T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
    (w : ℝ → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (hw : σ'.IsSmoothZerothOrderPath σ' w) (hT : σX.ExtendsSmoothly σ' fun _ u => T u) :
    σX.ExtendsSmoothly σ' fun t u => w t (T u) :=
  (hLA _ σX _ σ' _ σ' _ σ').2.2.2.2.1 (fun _ u => T u) w hT hw

theorem pathBlockSqNorms_eq_inner (σ' : InnerProductScale B.configCocycle.smoothSections) (w : ℝ → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (t : ℝ)
    (hw : ∀ ψ ψ', σ'.innerForm 0 (w t ψ) ψ' = (𝒟.metric t).l2Inner ψ.1 ψ'.1) (β : Fin E.numBlocks)
    (T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (hT : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = sndComponentMap (E.blockProjection β) (u.1 a x))
    (u : B.configCocycle.smoothSections) : pathBlockSqNorms 𝒟 E t u β = σ'.innerForm 0 (w t (T u)) (T u) := by
  rw [hw]
  unfold pathBlockSqNorms BlockWeightedExtension.blockSqNorms CompatibleMetric.l2Inner
  congr 1
  funext a x
  show ‖E.blockProjection β (u.1 a x).snd‖ ^ 2 = _
  by_cases hx : x ∈ 𝒜.chartTarget a
  · rw [hT u a x hx, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2, sndComponentMap_fst, sndComponentMap_snd]
    simp
  · rw [section_eq_zero_of_not_mem_chartTarget (T u) hx, section_eq_zero_of_not_mem_chartTarget u hx]
    simp

theorem hasSmoothExtensionsInto_pathBlockSqNorms (hLA : SmoothLiftCalculus) (hLA2 : SmoothExtensionClosedUnderOperations) (σX σ' : InnerProductScale B.configCocycle.smoothSections)
    (T : Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
    (hT : ∀ β u a, ∀ x ∈ 𝒜.chartTarget a, (T β u).1 a x = sndComponentMap (E.blockProjection β) (u.1 a x))
    (hTl : ∀ β, σX.ExtendsSmoothly σ' fun _ u => T β u)
    (w : ℝ → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (hw0 : σ'.IsSmoothZerothOrderPath σ' w)
    (hw : ∀ t ψ ψ', σ'.innerForm 0 (w t ψ) ψ' = (𝒟.metric t).l2Inner ψ.1 ψ'.1) :
    σX.HasSmoothExtensionsInto fun t u => pathBlockSqNorms 𝒟 E t u := by
  have h2 := hLA2 _ σX _ σ' ℝ ℝ
  have e : (fun t u => pathBlockSqNorms 𝒟 E t u) = fun t u β => σ'.innerForm 0 (w t (T β u)) (T β u) := by
    funext t u β
    exact pathBlockSqNorms_eq_inner 𝒟 E σ' w t (hw t) β (T β) (hT β) u
  rw [e]
  exact h2.2.1 E.numBlocks _ fun β => h2.2.2.2 _ _ (extendsSmoothly_zerothOrderPath_comp hLA σX σ' (T β) w hw0 (hTl β)) (hTl β)

theorem extendsSmoothly_weightedPerturbation (hLA : SmoothLiftCalculus) (hLA2 : SmoothExtensionClosedUnderOperations) (hE : E.IsAdmissible P) (σX : InnerProductScale B.configCocycle.smoothSections) (σY : InnerProductScale B.equationCocycle.smoothSections)
    (Q : GaugeFactor r s → Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hQ : ∀ f β, σX.IsTameBilinear σX σY (Q f β)) (hn : σX.HasSmoothExtensionsInto fun t u => pathBlockSqNorms 𝒟 E t u) :
    σX.ExtendsSmoothly σY (weightedPerturbation 𝒟 E Q) := by
  have h2 := hLA2 _ σX _ σY ℝ ℝ
  have h6 := (hLA _ σX _ σX _ σX _ σY).2.2.2.2.2
  have hid := (hLA _ σX _ σX _ σX _ σX).2.1
  refine extendsSmoothly_sum hLA σX σY Finset.univ _ fun β _ =>
    extendsSmoothly_sum hLA σX σY Finset.univ _ fun f _ => ?_
  refine h2.2.2.1 _ _ (hasSmoothExtensionsInto_comp σX hn (fun t n => 𝒟.coupling t f * (1 - E.blockWeight n β)) ?_)
    (h6 _ _ (Q f β) hid hid (hQ f β))
  have ha : ContDiff ℝ ∞ fun n : Fin E.numBlocks → ℝ => E.blockWeight n β := (contDiff_apply ℝ ℝ β).comp hE.contDiff_weight_constraint.1
  have hc : ContDiff ℝ ∞ fun t : ℝ => 𝒟.coupling t f := (contDiff_apply ℝ ℝ f).comp 𝒟.contDiff_coupling
  exact (hc.comp contDiff_fst).mul (contDiff_const.sub (ha.comp contDiff_snd))

theorem hasSmoothExtensionsInto_pathConstraints (hE : E.IsAdmissible P) (σX : InnerProductScale B.configCocycle.smoothSections) (hn : σX.HasSmoothExtensionsInto fun t u => pathBlockSqNorms 𝒟 E t u) :
    σX.HasSmoothExtensionsInto (pathConstraints 𝒟 E) := by
  refine hasSmoothExtensionsInto_comp σX hn (fun _ n => WithLp.toLp 2 (E.constraint n)) ?_
  have : ContDiff ℝ ∞ fun n : Fin E.numBlocks → ℝ => WithLp.toLp 2 (E.constraint n) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin E.numConstraints => ℝ).symm.contDiff.comp hE.contDiff_weight_constraint.2
  exact this.comp contDiff_snd
end
