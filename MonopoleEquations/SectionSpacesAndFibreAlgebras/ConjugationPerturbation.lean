import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugateSection
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationCompletedExtension
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {b : Fin s} {cc : V →L[ℝ] V}
  {𝒟 : DeformationPath B} {J : Set ℝ}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem isFibrewise_pointwisePerturbation {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) :
    B.configCocycle.IsSmoothFibreMapFamily B.equationCocycle (fun t a y w => N t a y w.snd) where
  contDiffOn a := by
    have h := hN.isSmoothFibreMapFamily.contDiffOn a
    have hs : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace × ConfigurationFibre r s V => WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V z.2.2) :=
      (WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp contDiff_snd.snd
    have hL : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace × ConfigurationFibre r s V =>
        (z.1, z.2.1, WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V z.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk hs)
    exact h.comp hL.contDiffOn (fun z hz => ⟨mem_univ _, hz.2.1, mem_univ _⟩)
  apply_transition_eq t a b x hx v := hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v.snd

section
variable (hE : ContinuousExtensionProperties) (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ)
  (CX : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (u₀ : B.configCocycle.smoothSections) (hrel : ∀ u, IsConjugateSection 𝒟 t b cc u (CX u + u₀))
  (α : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) ≃L[ℝ] ℛ.scaledSystem.configScale.CompletedLevel (7 + 1))
  (hα : ∀ u, α (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (CX u))

include hE hP hN hrel hα in
set_option maxHeartbeats 1600000 in
theorem perturbation_affineConj_eq (hNE : SmoothCompositionDifferentiable) (hNC : SmoothCompositionContinuous) (hK : BundleCocyclesOrthogonal)
    (hNc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ v, N t a x (cc v) = EquationFibre.chargeConj b cc (N t a x v))
    (CY : B.equationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections) (hY : ∀ u a x, (CY u).1 a x = EquationFibre.chargeConj b cc (u.1 a x))
    (β : ℛ.scaledSystem.equationScale.CompletedLevel 7 ≃L[ℝ] ℛ.scaledSystem.equationScale.CompletedLevel 7) (hβ : ∀ u, β (ℛ.scaledSystem.equationScale.toCompletedLevel 7 u) = ℛ.scaledSystem.equationScale.toCompletedLevel 7 (CY u))
    (x : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) : ℛ.perturbationTerm N t (α x + ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) = β (ℛ.perturbationTerm N t x) := by
  obtain ⟨hκX, hκY, -⟩ := hK X 𝒜 r s V P hP B
  have hfib := isFibrewise_pointwisePerturbation hN
  have hnem := (hNE X 𝒜 _ B.configCocycle hκX _ B.equationCocycle hκY ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm _ hfib (7 + 1)
    (by norm_num)).1
  have hex := (hNC X 𝒜 _ B.configCocycle hκX _ B.equationCocycle hκY ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm _ hfib).1
  choose Fn hFn using hex
  have cp : Continuous (ℛ.perturbationTerm N t) := ((ℛ.scaledSystem.equationScale.inclusion (7 + 1) 7).continuous.comp
    (hnem.1.continuous.comp (continuous_const.prodMk continuous_id))).neg
  have hv : ∀ u, ℛ.perturbationTerm N t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = -ℛ.scaledSystem.equationScale.toCompletedLevel 7 (Fn t u) := fun u => by
    unfold OrientedCompletedRealization.perturbationTerm
    rw [hnem.2 t u _ (hFn t u), inclusion_toCompletedLevel hE _ (by norm_num)]
  refine eq_of_continuous_of_eq_on_toCompletedLevel hE ℛ.scaledSystem.configScale (7 + 1) (fun x => ℛ.perturbationTerm N t (α x + ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀))
    (fun x => β (ℛ.perturbationTerm N t x)) (cp.comp (α.continuous.add continuous_const)) (β.continuous.comp cp)
    (fun u => ?_) x
  have e : Fn t (CX u + u₀) = CY (Fn t u) := smoothSections_ext fun a y hy => by
    have h1 : ((CX u + u₀).1 a y).snd = cc (u.1 a y).snd := (hrel u).spinor_eq a y hy
    rw [hFn t _ a y hy, hY, hFn t u a y hy, h1, hNc a y hy]
  rw [hα, ← map_add, hv, hv, map_neg, hβ, e]

include hP hN hrel hα in
set_option maxHeartbeats 1600000 in
theorem affineConj_mem_domain_of_mem_zeroSet (hA : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc)
    (hk : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
    (hGV : ScaledSystemValid) (hSG : LevelCompletionGaugeRegularity) (hGI : GeometricIrreducibleIff) (hRP : RealizationPerturbationAdmissible) (hRZ : RealizationZerosProperties)
    (hg : ∀ g, ∃ g₂, ∀ x, ℛ.gaugeSystem.action t g₂ (α x + ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) =
      α (ℛ.gaugeSystem.action t g x) + ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀)
    {O O' : Set (ℝ × B.configCocycle.smoothSections)} (hO : 𝒟.IsAdmissibleDomain O) (hO' : 𝒟.IsAdmissibleDomain O')
    (hOO : ∀ u u', IsConjugateSection 𝒟 t b cc u u' → (t, u) ∈ O → (t, u') ∈ O')
    (x : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) (hx : (t, x) ∈ (ℛ.perturbedSystem N O).zeroSet) :
    (t, α x + ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) ∈ ℛ.gaugeSystem.domain ∩ ℛ.completedDomain O' := by
  have hV : ℛ.scaledSystem.IsAdmissible := hGV X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  have p1 := (hRP X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O hO
  have p2 := (hRP X 𝒜 r s V P hP B 𝒟 J ℛ N hN).2 O' hO'
  have sg := (hSG _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).2 t
  have gi := hGI X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t
  obtain ⟨γ, u, hγ⟩ := (hRZ X 𝒜 r s V P hP B 𝒟 J ℛ N hN O hO).2.1 _ hx
  have hγ' : ℛ.gaugeSystem.action t γ x = ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u := hγ
  have m1 : (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.gaugeSystem.domain := hγ' ▸ ℛ.isOrientedIndexZero.isAdmissible.act_mem_domain t x γ hx.1.1
  have m2 : (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) ∈ ℛ.completedDomain O := hγ' ▸ p1.1.2 t x γ hx.1.2
  have n1 : (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (CX u + u₀)) ∈ ℛ.gaugeSystem.domain :=
    (sg _).2 ⟨((sg u).1 m1).1, (gi _).2 (irreducible_of_eqOn_conj hA hc hk _ (hrel u).1 (hrel u).2 ((gi u).1 ((sg u).1 m1).2))⟩
  have n2 : (t, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (CX u + u₀)) ∈ ℛ.completedDomain O' :=
    (p2.2.1 t _).2 (hOO _ _ (hrel u) ((p1.2.1 t u).1 m2))
  obtain ⟨g₂, hg₂⟩ := hg γ
  have e : α x + ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀ = ℛ.gaugeSystem.action t g₂⁻¹ (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (CX u + u₀)) := by
    rw [map_add, ← hα, ← hγ', ← hg₂, ← ℛ.isOrientedIndexZero.isAdmissible.act_mul, inv_mul_cancel, ℛ.isOrientedIndexZero.isAdmissible.act_one]
  rw [e]
  exact ⟨ℛ.isOrientedIndexZero.isAdmissible.act_mem_domain t _ _ n1, p2.1.2 t _ _ n2⟩
end

end RealStructureConjugation
end MonopoleEquations
