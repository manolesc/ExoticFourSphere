import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationSectionCocycles
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {b : Fin s} {cc : V →L[ℝ] V}

def IsConjugateSection (𝒟 : DeformationPath B) (t : ℝ) (b : Fin s) (cc : V →L[ℝ] V) (u u' : B.configCocycle.smoothSections) : Prop :=
  𝒜.EqOnTargets ((𝒟.configuration t u.1).chargeConj b cc).potential (𝒟.configuration t u'.1).potential ∧ 𝒜.EqOnTargets ((𝒟.configuration t u.1).chargeConj b cc).matterField (𝒟.configuration t u'.1).matterField

variable {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem} {t : ℝ}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem IsConjugateSection.potential_eq {u u' : B.configCocycle.smoothSections} (h : IsConjugateSection 𝒟 t b cc u u') (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (𝒟.configuration t u'.1).potential a x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) ((𝒟.configuration t u.1).potential a x) := (h.1 a hx).symm

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem IsConjugateSection.spinor_eq {u u' : B.configCocycle.smoothSections} (h : IsConjugateSection 𝒟 t b cc u u') (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    (𝒟.configuration t u'.1).matterField a x = cc ((𝒟.configuration t u.1).matterField a x) := (h.2 a hx).symm

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem IsConjugateSection.unique {u u' u'' : B.configCocycle.smoothSections} (h : IsConjugateSection 𝒟 t b cc u u') (h' : IsConjugateSection 𝒟 t b cc u u'') : u' = u'' :=
  smoothSections_ext fun a x hx => withLp_prod_ext
    (add_left_cancel (((h.potential_eq a x hx).trans (h'.potential_eq a x hx).symm : 𝒟.referencePotential t a x + _ = 𝒟.referencePotential t a x + _)))
    ((h.spinor_eq a x hx).trans (h'.spinor_eq a x hx).symm)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem IsConjugateSection.isConjugateSection_symm (hA : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc) {u u' : B.configCocycle.smoothSections} (h : IsConjugateSection 𝒟 t b cc u u') :
    IsConjugateSection 𝒟 t b cc u' u :=
  ⟨fun a x hx => by
    show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) ((𝒟.configuration t u'.1).potential a x) = _
    rw [h.potential_eq a x hx, cotangentTensorMap_conj_conj hA], fun a x hx => by
    show cc ((𝒟.configuration t u'.1).matterField a x) = _
    rw [h.spinor_eq a x hx, conj_conj hc]⟩

section
variable (hD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮) (hA : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc)
  (hk : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
  (CX : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
  (hX : ∀ u a x, (CX u).1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc (u.1 a x))
  (CY : B.equationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
  (hY : ∀ u a x, (CY u).1 a x = EquationFibre.chargeConj b cc (u.1 a x))
  (CL : B.adjointCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections) (hL : ∀ u a x, (CL u).1 a x = InfinitesimalGaugeAlgebra.conjFactorDifferential b (u.1 a x))

include hD hP geo hA hc hk hX in
theorem exists_isConjugateSection_add (t : ℝ) : ∃ u₀, ∀ u, IsConjugateSection 𝒟 t b cc u (CX u + u₀) := by
  have dict := hD X 𝒜 r s V P hP B 𝒟 𝒮 geo t
  obtain ⟨u₀, h1, h2⟩ := dict.2.1 _ (isConfiguration_conj hA hc hk _ (dict.1 0))
  refine ⟨u₀, fun u => ⟨fun a x hx => ?_, fun a x hx => ?_⟩⟩
  · have h3 : 𝒟.referencePotential t a x + (u₀.1 a x).fst = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (𝒟.referencePotential t a x + 0) := h1 a hx
    show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (𝒟.referencePotential t a x + (u.1 a x).fst) = 𝒟.referencePotential t a x + (((CX u).1 a x).fst + (u₀.1 a x).fst)
    have h4 : ((CX u).1 a x).fst = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (u.1 a x).fst := by rw [hX]; rfl
    rw [add_zero] at h3
    rw [h4, map_add, ← h3]; abel
  · have h3 : (u₀.1 a x).snd = cc 0 := h2 a hx
    show cc (u.1 a x).snd = ((CX u).1 a x).snd + (u₀.1 a x).snd
    have h4 : ((CX u).1 a x).snd = cc (u.1 a x).snd := by rw [hX]; rfl
    rw [h3, h4, map_zero, add_zero]

include hD hP geo hA hc hY in
theorem equations_conj_of_isConjugateSection (hη : 𝒜.EqOnTargets (𝒟.perturbation t) 0) {u u' : B.configCocycle.smoothSections} (h : IsConjugateSection 𝒟 t b cc u u') :
    𝒮.equation t u' = CY (𝒮.equation t u) := by
  have dict := hD X 𝒜 r s V P hP B 𝒟 𝒮 geo t
  refine smoothSections_ext fun a x hx => ?_
  have h0 : 𝒟.perturbation t a x = 0 := hη a hx
  rw [hY, (dict.2.2.2.2.2.2 u' a x hx).1, (dict.2.2.2.2.2.2 u a x hx).1, h0, sub_zero, sub_zero,
    curvatureEquation_conj hA hc _ (differentiableAt_of_contDiffOn_chartTarget hx ((dict.1 u).isConnection.smooth a)) (eventuallyEq_of_eqOn_chartTarget hx (h.potential_eq a)) (h.spinor_eq a x hx),
    firstOrderOperator_conj hc (h.potential_eq a x hx) (differentiableAt_of_contDiffOn_chartTarget hx ((dict.1 u).isSmoothSection.1 a)) (eventuallyEq_of_eqOn_chartTarget hx (h.spinor_eq a))]
  rfl

include hD hP geo hA hc hX hL in
theorem deformation_conj_of_isConjugateSection {u u' : B.configCocycle.smoothSections} (h : IsConjugateSection 𝒟 t b cc u u') (v : B.configCocycle.smoothSections) :
    𝒮.sliceOperator t u' (CX v) = CL (𝒮.sliceOperator t u v) := by
  have dict := hD X 𝒜 r s V P hP B 𝒟 𝒮 geo t
  refine smoothSections_ext fun a x hx => ?_
  have key : ∀ (u' v' : B.configCocycle.smoothSections), (𝒮.sliceOperator t u' v').1 a x = (P.deformationOperator (𝒟.coupling t) ((𝒟.metric t).frame a)
      ((𝒟.configuration t u'.1).potential a) ((𝒟.configuration t u'.1).matterField a) (v'.1 a) x).fst.fst := by
    intro u' v'
    rw [(dict.2.2.2.2.2.2 u' a x hx).2.1 v']; rfl
  rw [hL, key, key]
  exact deformationOperator_fst_fst_conj hA hc _ (h.potential_eq a x hx) (h.spinor_eq a x hx) (differentiableAt_of_contDiffOn_chartTarget hx (v.2.1.1 a)) (eventuallyEq_of_eqOn_chartTarget hx fun y _ => hX v a y)

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem tup_equationAction_eq (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (y : EquationFibre r s V) :
    (P.gaugeToFibreAlgebra g).actOnEquation y = WithLp.toLp 2 (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) y.fst, P.groupAction g y.snd) := by
  obtain ⟨-, h1, -, h3⟩ := (hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (InfinitesimalGaugeAlgebra.adjointAction g) (P.groupAction g) (P.groupAction g)
  show WithLp.toLp 2 (selfDualTensorMap 1 (P.gaugeToFibreAlgebra g).adjointPart y.fst, (P.gaugeToFibreAlgebra g).negativePart y.snd) = _
  unfold QuaternionicRepresentation.gaugeToFibreAlgebra
  rw [h1, h3]

include hD hP geo hA hc hk hY in
theorem exists_gauge_isConjugateSection_act (hW : FibreAlgebraOperationsContinuousLinear) {w : B.fibreAlgebraCocycle.smoothSections} (hw : w ∈ 𝒮.gaugeGroup) : ∃ w' ∈ 𝒮.gaugeGroup,
    (∀ u u', IsConjugateSection 𝒟 t b cc u u' → IsConjugateSection 𝒟 t b cc (𝒮.gaugeAction t w u) (𝒮.gaugeAction t w' u')) ∧
    ∀ y, 𝒮.equationRep w' (CY y) = CY (𝒮.equationRep w y) := by
  have dict := hD X 𝒜 r s V P hP B 𝒟 𝒮 geo t
  obtain ⟨g, hg, hwg⟩ := (geo.mem_gaugeGroup_iff w).1 hw
  have hg' := isGauge_conjFactor hA hk hg
  obtain ⟨w', hw', hwg'⟩ := dict.2.2.1 _ hg'
  refine ⟨w', hw', fun u u' h => ?_, fun y => smoothSections_ext fun a x hx => ?_⟩
  · obtain ⟨a1, a2⟩ := dict.2.2.2.1 g w hg hwg u
    obtain ⟨b1, b2⟩ := dict.2.2.2.1 _ w' hg' hwg' u'
    refine ⟨fun a x hx => ?_, fun a x hx => ?_⟩
    · show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) ((𝒟.configuration t (𝒮.gaugeAction t w u).1).potential a x) = _
      rw [a1 a hx, b1 a hx]
      exact (gaugeTransformPotential_conj hA (h.potential_eq a x hx) (differentiableAt_of_contDiffOn_chartTarget hx (hg.smooth a)) (Filter.EventuallyEq.refl _ _)).symm
    · show cc ((𝒟.configuration t (𝒮.gaugeAction t w u).1).matterField a x) = _
      rw [a2 a hx, b2 a hx]
      show cc (P.groupAction (g a x) _) = P.groupAction (GaugeAmbientAlgebra.conjFactor b (g a x)) _
      rw [h.spinor_eq a x hx, action_conjFactor_conj hc]
  · rw [hY, geo.equationRep_apply w' _ a x hx, geo.equationRep_apply w _ a x hx, hwg a x hx, hwg' a x hx, tup_equationAction_eq hW hP, tup_equationAction_eq hW hP, hY]
    refine withLp_prod_ext ?_ (action_conjFactor_conj hc _ _)
    show selfDualTensorMap 1 _ (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) _) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (selfDualTensorMap 1 _ _)
    ext1 i
    simp only [selfDualTensorMap_one_apply, (hA r s b).2.2.2.2.2.1]
end

end RealStructureConjugation
end MonopoleEquations
