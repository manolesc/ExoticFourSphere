import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TameFibreOperations

section
variable {A A' W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def inj (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i : Fin 4) : W →L[ℝ] CotangentTensor W :=
  piLpCLM fun j => if j = i then ContinuousLinearMap.id ℝ W else 0

def bilinearOfComponents (T : Fin 4 → A →L[ℝ] A' →L[ℝ] W) : A →L[ℝ] A' →L[ℝ] CotangentTensor W :=
  ∑ i, ContinuousLinearMap.compL ℝ A' W (CotangentTensor W) (inj W i) ∘L T i

theorem componentwiseBilinear_apply (T : Fin 4 → A →L[ℝ] A' →L[ℝ] W) (a : A) (b : A') (i : Fin 4) :
    bilinearOfComponents T a b i = T i a b := by
  have h : bilinearOfComponents T a b = ∑ j, inj W j (T j a b) := by
    simp [bilinearOfComponents]
  have h2 : piLpProj W i (bilinearOfComponents T a b) = T i a b := by
    have h3 : ∀ x, (if i = x then ContinuousLinearMap.id ℝ W else 0 : W →L[ℝ] W) (T x a b) =
        if i = x then T x a b else 0 := by
      intro x; split_ifs <;> simp
    rw [h, map_sum]
    simp [inj, piLpCLM_apply, piLpProj_apply, h3]
  exact h2
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem isSmooth_const {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (c : A) :
    𝒜.IsSmooth (fun _ _ => c) := fun _ => contDiffOn_const

theorem isTameBilinear_of_pointwise (h : CoordinateScaleBilinearBounds) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (c : IsEquivalentToCoordinateNorm σ) (c' : IsEquivalentToCoordinateNorm σ')
    (c'' : IsEquivalentToCoordinateNorm σ'') (Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (β : W →L[ℝ] W' →L[ℝ] W'')
    (hQ : ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (Q u v).1 a x = β (u.1 a x) (v.1 a x)) : σ.IsTameBilinear σ' σ'' Q :=
  h X 𝒜 W κ hκ W' κ' hκ' W'' κ'' hκ'' σ σ' σ'' c c' c'' Q ⟨fun _ _ => β, isSmooth_const _, hQ⟩

theorem isBoundedLinear_of_pointwise (h : CoordinateScaleDifferentialBounds) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections}
    (c : IsEquivalentToCoordinateNorm σ) (c' : IsEquivalentToCoordinateNorm σ') (T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (β : W →L[ℝ] W')
    (hT : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = β (u.1 a x)) (k : ℕ) : σ.IsBoundedLinear σ' k k T :=
  (h X 𝒜 W κ hκ W' κ' hκ' σ σ' c c' T k).2.1 ⟨fun _ _ => β, isSmooth_const _, hT⟩

theorem contDiff_bilinearExtension_of_pointwise (h : ContDiffFamilyBilinearAndSection) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (c : IsEquivalentToCoordinateNorm σ) (c' : IsEquivalentToCoordinateNorm σ')
    (c'' : IsEquivalentToCoordinateNorm σ'') (Q : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (β : ℝ → W →L[ℝ] W' →L[ℝ] W'')
    (hβ : ContDiff ℝ ∞ β)
    (hQ : ∀ t u v a, ∀ x ∈ 𝒜.chartTarget a, (Q t u v).1 a x = β t (u.1 a x) (v.1 a x)) (m j : ℕ)
    (hm : 7 ≤ m) (hj : j ≤ m) : ContDiff ℝ ∞ fun t => σ.bilinearExtension σ' σ'' m j j (Q t) :=
  (h X 𝒜 W κ hκ W' κ' hκ' W'' κ'' hκ'' σ σ' σ'' c c' c'').1 Q (fun t _ _ => β t)
    (fun _ => (hβ.comp contDiff_fst).contDiffOn) (fun t => hQ t) m j hm hj
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem isTameBilinear_mul (h : CoordinateScaleBilinearBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V} (hL : ∀ w w', L w w' = w.mul w') :
    𝒮.algebraScale.IsTameBilinear 𝒮.algebraScale 𝒮.algebraScale 𝒮.mul :=
  isTameBilinear_of_pointwise h hA hA hA hG.algebraScale_isEquivalent hG.algebraScale_isEquivalent hG.algebraScale_isEquivalent _ L fun u v a x hx => by rw [hG.mul_apply u v a x hx, hL]
theorem isTameBilinear_configAction (h : CoordinateScaleBilinearBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hX : B.configCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : FibreAlgebra r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V} (hL : ∀ w u, L w u = w.actOnConfig u) :
    𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.configScale 𝒮.configRep :=
  isTameBilinear_of_pointwise h hA hX hX hG.algebraScale_isEquivalent hG.configScale_isEquivalentToCoordinateNorm hG.configScale_isEquivalentToCoordinateNorm _ L fun u v a x hx => by rw [hG.configRep_apply u v a x hx, hL]
theorem isTameBilinear_equationAction (h : CoordinateScaleBilinearBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hY : B.equationCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : FibreAlgebra r s V →L[ℝ] EquationFibre r s V →L[ℝ] EquationFibre r s V} (hL : ∀ w u, L w u = w.actOnEquation u) :
    𝒮.algebraScale.IsTameBilinear 𝒮.equationScale 𝒮.equationScale 𝒮.equationRep :=
  isTameBilinear_of_pointwise h hA hY hY hG.algebraScale_isEquivalent hG.equationScale_isEquivalentToCoordinateNorm hG.equationScale_isEquivalentToCoordinateNorm _ L fun u v a x hx => by rw [hG.equationRep_apply u v a x hx, hL]
theorem isTameBilinear_infinitesimalGaugeRep (h : CoordinateScaleBilinearBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hL' : B.adjointCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : FibreAlgebra r s V →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s} (hL : ∀ w, L w = w.adjointPart) :
    𝒮.algebraScale.IsTameBilinear 𝒮.infinitesimalScale 𝒮.infinitesimalScale 𝒮.infinitesimalGaugeRep :=
  isTameBilinear_of_pointwise h hA hL' hL' hG.algebraScale_isEquivalent hG.infinitesimalScale_isEquivalent hG.infinitesimalScale_isEquivalent _ L fun u v a x hx => by rw [hG.adjointRep_apply u v a x hx, hL]
theorem isTameBilinear_derivCoupling (h : CoordinateScaleBilinearBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hX : B.configCocycle.IsOrthogonalCocycle) (hT : (B.cotangentTensorCocycle B.fibreAlgebraCocycle).IsOrthogonalCocycle)
    (hG : 𝒟.IsGeometric 𝒮) {L : CotangentTensor (FibreAlgebra r s V) →L[ℝ] FibreAlgebra r s V →L[ℝ] ConfigurationFibre r s V}
    (hL : ∀ τ w, L τ w = FibreAlgebra.negDerivMulStar τ w) : 𝒮.formScale.IsTameBilinear 𝒮.algebraScale 𝒮.configScale 𝒮.derivCoupling :=
  isTameBilinear_of_pointwise h hT hA hX hG.formScale_isEquivalent hG.algebraScale_isEquivalent hG.configScale_isEquivalentToCoordinateNorm _ L fun u v a x hx => by rw [hG.derivCoupling_apply u v a x hx, hL]

def gaugeAlgebraComponentComp (L : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V) (i : Fin 4) : ConfigurationFibre r s V →L[ℝ] FibreAlgebra r s V :=
  L ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V

theorem compFstComponent_apply (L : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V) (i : Fin 4) (w : ConfigurationFibre r s V) :
    gaugeAlgebraComponentComp L i w = L (w.fst i) := rfl
theorem isTameBilinear_rightCoupling (h : CoordinateScaleBilinearBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hX : B.configCocycle.IsOrthogonalCocycle) (hT : (B.cotangentTensorCocycle B.fibreAlgebraCocycle).IsOrthogonalCocycle)
    (hG : 𝒟.IsGeometric 𝒮) {L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V} (hL : ∀ w w', L w w' = w.mul w')
    {J : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V} (hJ : ∀ ξ, J ξ = P.infinitesimalToFibreAlgebra ξ) : 𝒮.algebraScale.IsTameBilinear 𝒮.configScale 𝒮.formScale 𝒮.gaugeMulConfig :=
  isTameBilinear_of_pointwise h hA hX hT hG.algebraScale_isEquivalent hG.configScale_isEquivalentToCoordinateNorm hG.formScale_isEquivalent _
    (bilinearOfComponents fun i => L.bilinearComp (ContinuousLinearMap.id ℝ _) (gaugeAlgebraComponentComp J i)) fun u v a x hx => by
    refine PiLp.ext fun i => ?_
    rw [hG.gaugeMulConfig_apply u v a x hx i, componentwiseBilinear_apply, ContinuousLinearMap.bilinearComp_apply, hL]
    simp only [ContinuousLinearMap.id_apply, compFstComponent_apply, hJ]
theorem isTameBilinear_leftCoupling (h : CoordinateScaleBilinearBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hX : B.configCocycle.IsOrthogonalCocycle) (hT : (B.cotangentTensorCocycle B.fibreAlgebraCocycle).IsOrthogonalCocycle)
    (hG : 𝒟.IsGeometric 𝒮) {L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V} (hL : ∀ w w', L w w' = w.mul w')
    {J : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V} (hJ : ∀ ξ, J ξ = P.infinitesimalToFibreAlgebra ξ) : 𝒮.configScale.IsTameBilinear 𝒮.algebraScale 𝒮.formScale 𝒮.configMulGauge :=
  isTameBilinear_of_pointwise h hX hA hT hG.configScale_isEquivalentToCoordinateNorm hG.algebraScale_isEquivalent hG.formScale_isEquivalent _
    (bilinearOfComponents fun i => L.bilinearComp (gaugeAlgebraComponentComp J i) (ContinuousLinearMap.id ℝ _)) fun u v a x hx => by
    refine PiLp.ext fun i => ?_
    rw [hG.configMulGauge_apply u v a x hx i, componentwiseBilinear_apply, ContinuousLinearMap.bilinearComp_apply, hL]
    simp only [ContinuousLinearMap.id_apply, compFstComponent_apply, hJ]
theorem isTameBilinear_quadraticTerm (h : CoordinateScaleBilinearBounds) (hX : B.configCocycle.IsOrthogonalCocycle) (hY : B.equationCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : (GaugeFactor r s → ℝ) → ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] EquationFibre r s V}
    (hL : ∀ c u v, L c u v = P.equationQuadraticPart c u v) (t : ℝ) : 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.equationScale (𝒮.quadraticTerm t) :=
  isTameBilinear_of_pointwise h hX hX hY hG.configScale_isEquivalentToCoordinateNorm hG.configScale_isEquivalentToCoordinateNorm hG.equationScale_isEquivalentToCoordinateNorm _ (L (𝒟.coupling t)) fun u v a x hx => by
    rw [hG.quadraticTerm_apply t u v a x hx, hL]
theorem contDiff_bilinearExtension_quadraticTerm (h : ContDiffFamilyBilinearAndSection) (hX : B.configCocycle.IsOrthogonalCocycle) (hY : B.equationCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : (GaugeFactor r s → ℝ) → ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] EquationFibre r s V} (hc : ContDiff ℝ ∞ L)
    (hL : ∀ c u v, L c u v = P.equationQuadraticPart c u v) (m j : ℕ) (hm : 7 ≤ m) (hj : j ≤ m) :
    ContDiff ℝ ∞ fun t => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale m j j (𝒮.quadraticTerm t) :=
  contDiff_bilinearExtension_of_pointwise h hX hX hY hG.configScale_isEquivalentToCoordinateNorm hG.configScale_isEquivalentToCoordinateNorm hG.equationScale_isEquivalentToCoordinateNorm _ (fun t => L (𝒟.coupling t)) (hc.comp 𝒟.contDiff_coupling)
    (fun t u v a x hx => by rw [hG.quadraticTerm_apply t u v a x hx, hL]) m j hm hj
theorem isTameBilinear_quadraticGaugeTerm (h : CoordinateScaleBilinearBounds) (hX : B.configCocycle.IsOrthogonalCocycle) (hL' : B.adjointCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] InfinitesimalGaugeAlgebra r s} (hL : ∀ u v, L u v = P.gaugeFixingQuadraticPart u v) :
    𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.infinitesimalScale 𝒮.sliceCorrection :=
  isTameBilinear_of_pointwise h hX hX hL' hG.configScale_isEquivalentToCoordinateNorm hG.configScale_isEquivalentToCoordinateNorm hG.infinitesimalScale_isEquivalent _ L fun u v a x hx => by rw [hG.sliceCorrection_apply u v a x hx, hL]
theorem isBoundedLinear_star (h : CoordinateScaleDifferentialBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮) {L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V}
    (hL : ∀ w, L w = w.star) (k : ℕ) : 𝒮.algebraScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.star :=
  isBoundedLinear_of_pointwise h hA hA hG.algebraScale_isEquivalent hG.algebraScale_isEquivalent _ L (fun u a x hx => by rw [hG.star_apply u a x hx, hL]) k
theorem isBoundedLinear_infinitesimalToFibreAlgebra (h : CoordinateScaleDifferentialBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hL' : B.adjointCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : InfinitesimalGaugeAlgebra r s →L[ℝ] FibreAlgebra r s V} (hL : ∀ ξ, L ξ = P.infinitesimalToFibreAlgebra ξ) (k : ℕ) : 𝒮.infinitesimalScale.IsBoundedLinear 𝒮.algebraScale k k 𝒮.infinitesimalEmbedding :=
  isBoundedLinear_of_pointwise h hL' hA hG.infinitesimalScale_isEquivalent hG.algebraScale_isEquivalent _ L (fun u a x hx => by rw [hG.infinitesimalInclusion_apply u a x hx, hL]) k
theorem isBoundedLinear_infinitesimalGaugeProjection (h : CoordinateScaleDifferentialBounds) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hL' : B.adjointCocycle.IsOrthogonalCocycle) (hG : 𝒟.IsGeometric 𝒮)
    {L : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s} (hL : ∀ w, L w = w.gaugePart) (k : ℕ) : 𝒮.algebraScale.IsBoundedLinear 𝒮.infinitesimalScale k k 𝒮.infinitesimalGaugeProjection :=
  isBoundedLinear_of_pointwise h hA hL' hG.algebraScale_isEquivalent hG.infinitesimalScale_isEquivalent _ (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L L) (fun u a x hx => by
    rw [hG.infinitesimalGaugeProjection_apply u a x hx, ContinuousLinearMap.comp_apply, hL]) k
end
end TameFibreOperations

open TameFibreOperations in
theorem bilinearMapsBounded_of_coordinateBounds [Fact CoordinateScaleBilinearBounds] [Fact ContDiffFamilyBilinearAndSection] [Fact CoordinateScaleDifferentialBounds] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] : BilinearMapsBounded := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG
  have hK := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hW := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨hX, hY, hAd, hA, hT, -⟩ := hK
  obtain ⟨⟨Lm, hLm⟩, ⟨Ls, hLs⟩, ⟨LX, hLX⟩, ⟨LY, hLY⟩, ⟨Lad, hLad⟩, -, -, ⟨Lg, hLg⟩, -, ⟨Lb, hLb⟩,
    ⟨Lj, hLj⟩, ⟨LQ, hLQc, hLQ⟩, ⟨LE, hLE⟩, -⟩ := hW
  have hB : CoordinateScaleBilinearBounds := Fact.out
  have hD : CoordinateScaleDifferentialBounds := Fact.out
  have hC : ContDiffFamilyBilinearAndSection := Fact.out
  exact ⟨isTameBilinear_mul hB hA hG hLm, isTameBilinear_configAction hB hA hX hG hLX, isTameBilinear_equationAction hB hA hY hG hLY, isTameBilinear_infinitesimalGaugeRep hB hA hAd hG hLad,
    isTameBilinear_derivCoupling hB hA hX hT hG hLb, isTameBilinear_rightCoupling hB hA hX hT hG hLm hLj, isTameBilinear_leftCoupling hB hA hX hT hG hLm hLj,
    isTameBilinear_quadraticTerm hB hX hY hG hLQ, contDiff_bilinearExtension_quadraticTerm hC hX hY hG hLQc hLQ, isTameBilinear_quadraticGaugeTerm hB hX hAd hG hLE, isBoundedLinear_star hD hA hG hLs,
    isBoundedLinear_infinitesimalToFibreAlgebra hD hA hAd hG hLj, isBoundedLinear_infinitesimalGaugeProjection hD hA hAd hG hLg⟩

instance instFactBilinearMapsBounded
    [Fact CoordinateScaleBilinearBounds] [Fact ContDiffFamilyBilinearAndSection] [Fact CoordinateScaleDifferentialBounds] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] : Fact BilinearMapsBounded :=
  ⟨bilinearMapsBounded_of_coordinateBounds⟩
end MonopoleEquations
