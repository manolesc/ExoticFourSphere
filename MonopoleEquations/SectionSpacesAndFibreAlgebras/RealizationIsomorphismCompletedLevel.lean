import MonopoleEquations.SectionSpacesAndFibreAlgebras.RealizationIsomorphismCongruence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationIsomorphism

theorem exists_continuousLinearEquiv_completedLevel (hE : ContinuousExtensionProperties) {S : Type} [AddCommGroup S] [Module ℝ S] {σ τ : InnerProductScale S} (h : σ.IsEquivalent τ)
    (k : ℕ) : ∃ a : σ.CompletedLevel k ≃L[ℝ] τ.CompletedLevel k, (∀ x, a x = σ.continuousExtension τ k k LinearMap.id x) ∧
      (∀ y, a.symm y = τ.continuousExtension σ k k LinearMap.id y) ∧ ∀ u, a (σ.toCompletedLevel k u) = τ.toCompletedLevel k u := by
  have h1 := (hE S σ S τ k k).2.2.2.2.2.2.2.1 _ (h k).1
  have h2 := (hE S τ S σ k k).2.2.2.2.2.2.2.1 _ (h k).2
  refine ⟨ContinuousLinearEquiv.equivOfInverse (σ.continuousExtension τ k k LinearMap.id) (τ.continuousExtension σ k k LinearMap.id)
    (fun x => ?_) (fun y => ?_), fun _ => rfl, fun _ => rfl, h1⟩
  · refine (hE S σ S τ k k).2.2.1.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    rw [h1, h2]; rfl
  · refine (hE S τ S σ k k).2.2.1.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
    rw [h2, h1]; rfl

section
variable {S X X' Y Y' : Type} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
theorem affine_apply_eq_of_denseRange (i : S →ₗ[ℝ] X) (i' : S →ₗ[ℝ] X') (hd : DenseRange i) (a : X ≃L[ℝ] X') (b : Y ≃L[ℝ] Y')
    (ha : ∀ u, a (i u) = i' u) (u₀ : S) (f : X → Y) (f' : X' → Y') (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ u, f' (i' (u + u₀)) = b (f (i u))) (x : X) : f' (a x + i' u₀) = b (f x) := by
  refine hd.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [ha, ← map_add, h]
theorem affine_apply_apply_eq_of_denseRange (i : S →ₗ[ℝ] X) (i' : S →ₗ[ℝ] X') (hd : DenseRange i) (a : X ≃L[ℝ] X') (b : Y ≃L[ℝ] Y')
    (ha : ∀ u, a (i u) = i' u) (u₀ : S) (f : X → X →L[ℝ] Y) (f' : X' → X' →L[ℝ] Y') (hf : Continuous f)
    (hf' : Continuous f') (h : ∀ u v, f' (i' (u + u₀)) (i' v) = b (f (i u) (i v))) (x v : X) :
    f' (a x + i' u₀) (a v) = b (f x v) := by
  refine hd.induction_on₂ (p := fun x v => f' (a x + i' u₀) (a v) = b (f x v))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun u w => ?_) x v
  rw [ha, ha, ← map_add, h]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isFibrewise_comp_snd {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) :
    B.configCocycle.IsSmoothFibreMapFamily B.equationCocycle (fun t a y w => N t a y w.snd) := by
  refine ⟨fun a => ?_, fun t a b x hx v => hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v.snd⟩
  have hc : ContDiff ℝ ∞ fun z : ℝ × RealFourSpace × ConfigurationFibre r s V => (z.1, z.2.1, orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V z.2.2) := by
    fun_prop
  exact (hN.isSmoothFibreMapFamily.contDiffOn a).comp hc.contDiffOn fun z hz => ⟨mem_univ _, hz.2.1, mem_univ _⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {𝒟 𝒟' : DeformationPath B} {J J' : Set ℝ}

theorem exists_section_perturbation_comp (hK : BundleCocyclesOrthogonal) (hC : SmoothCompositionContinuous) (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J)
    {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) (u : B.configCocycle.smoothSections) :
    ∃ y : B.equationCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, y.1 a x = N t a x (u.1 a x).snd :=
  (hC X 𝒜 _ B.configCocycle (hK X 𝒜 r s V P hP B).1 _ B.equationCocycle (hK X 𝒜 r s V P hP B).2.1 _ _ ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm _
    (isFibrewise_comp_snd hN)).1 t u

theorem perturbationTerm_toCompletedLevel (hE : ContinuousExtensionProperties) (hK : BundleCocyclesOrthogonal) (hC : SmoothCompositionDifferentiable) (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J)
    {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) (u : B.configCocycle.smoothSections) (y : B.equationCocycle.smoothSections)
    (hy : ∀ a, ∀ x ∈ 𝒜.chartTarget a, y.1 a x = N t a x (u.1 a x).snd) :
    ℛ.perturbationTerm N t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = -ℛ.scaledSystem.equationScale.toCompletedLevel 7 y := by
  have h := (hC X 𝒜 _ B.configCocycle (hK X 𝒜 r s V P hP B).1 _ B.equationCocycle (hK X 𝒜 r s V P hP B).2.1 _ _ ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm
    ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm _ (isFibrewise_comp_snd hN) (7 + 1) le_rfl).1.2 t u y hy
  unfold OrientedCompletedRealization.perturbationTerm
  rw [h, ((hE _ ℛ.scaledSystem.equationScale _ ℛ.scaledSystem.equationScale (7 + 1) 7).2.2.2.2.2.1 (by norm_num)).1]

theorem continuous_fieldEquation_add_perturbationTerm (hV : ScaledSystemValid) (hPre : LevelCompletionGlobalAxioms) (hRP : RealizationPerturbationAdmissible) (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J)
    {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) :
    Continuous (fun x => ℛ.gaugeSystem.fieldEquation t x + ℛ.perturbationTerm N t x) := by
  have h1 := (hPre _ _ _ _ _ ℛ.scaledSystem (hV X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric) 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).contDiff_fieldEquation
  have h2 := contDiffOn_univ.1 (hRP X 𝒜 r s V P hP B 𝒟 J ℛ N hN).1.contDiffOn
  exact (h1.continuous.add h2.continuous).comp (Continuous.prodMk_right t)

theorem continuous_gaugeFixing (hV : ScaledSystemValid) (hPre : LevelCompletionGlobalAxioms) (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (t : ℝ) :
    Continuous (ℛ.gaugeSystem.gaugeFixing t) := by
  have h1 := (hPre _ _ _ _ _ ℛ.scaledSystem (hV X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric) 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).contDiff_gaugeFixing
  exact h1.continuous.comp (Continuous.prodMk_right t)

theorem fieldEquation_gaugeFixing_toCompletedLevel (hE : ContinuousExtensionProperties) (hV : ScaledSystemValid) (hVal : LevelCompletionExtendsSmoothData) (hP : P.IsQuaternionicUnitary) (ℛ : OrientedCompletedRealization 𝒟 J) (t : ℝ)
    (u : B.configCocycle.smoothSections) : ℛ.gaugeSystem.fieldEquation t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = ℛ.scaledSystem.equationScale.toCompletedLevel 7 (ℛ.scaledSystem.equation t u) ∧
    ∀ v, ℛ.gaugeSystem.gaugeFixing t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) v) = ℛ.scaledSystem.infinitesimalScale.toCompletedLevel 7 (ℛ.scaledSystem.sliceOperator t u v) := by
  have h1 := (hVal _ _ _ _ _ ℛ.scaledSystem (hV X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric) 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue
    ℛ.isLevelCompletion).2.2.2.2 t u
  refine ⟨h1.1, fun v => ?_⟩
  rw [h1.2.2.2.2.2.2]
  exact (hE _ ℛ.scaledSystem.configScale _ ℛ.scaledSystem.infinitesimalScale (7 + 1) 7).2.2.2.2.2.2.2.1 _ h1.2.2.2.1 v

theorem gaugeFixing_affine_eq_of_sliceOperator_eq (hE : ContinuousExtensionProperties) (hV : ScaledSystemValid) (hVal : LevelCompletionExtendsSmoothData) (hPre : LevelCompletionGlobalAxioms) (hP : P.IsQuaternionicUnitary)
    (ℛ : OrientedCompletedRealization 𝒟 J) (ℛ' : OrientedCompletedRealization 𝒟' J') (t t' : ℝ) (u₀ : B.configCocycle.smoothSections)
    (a : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) ≃L[ℝ] ℛ'.scaledSystem.configScale.CompletedLevel (7 + 1)) (c : ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7 ≃L[ℝ] ℛ'.scaledSystem.infinitesimalScale.CompletedLevel 7)
    (ha : ∀ u, a (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u) (hc : ∀ u, c (ℛ.scaledSystem.infinitesimalScale.toCompletedLevel 7 u) = ℛ'.scaledSystem.infinitesimalScale.toCompletedLevel 7 u)
    (h : ∀ u v, ℛ'.scaledSystem.sliceOperator t' (u + u₀) v = ℛ.scaledSystem.sliceOperator t u v) (x v : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) :
    ℛ'.gaugeSystem.gaugeFixing t' (a x + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) (a v) = c (ℛ.gaugeSystem.gaugeFixing t x v) := by
  have c1 := continuous_gaugeFixing hV hPre hP ℛ t
  have c2 := continuous_gaugeFixing hV hPre hP ℛ' t'
  refine affine_apply_apply_eq_of_denseRange _ _ (hE _ ℛ.scaledSystem.configScale _ ℛ.scaledSystem.configScale (7 + 1) (7 + 1)).2.2.1 a c ha u₀ _ _ c1 c2 (fun u w => ?_) x v
  refine ((fieldEquation_gaugeFixing_toCompletedLevel hE hV hVal hP ℛ' t' _).2 w).trans ?_
  refine Eq.trans ?_ (congrArg c ((fieldEquation_gaugeFixing_toCompletedLevel hE hV hVal hP ℛ t u).2 w)).symm
  exact (congrArg _ (h u w)).trans (hc _).symm

theorem fieldEquation_add_perturbationTerm_affine_eq (hE : ContinuousExtensionProperties) (hK : BundleCocyclesOrthogonal) (hC : SmoothCompositionContinuous) (hNe : SmoothCompositionDifferentiable) (hV : ScaledSystemValid) (hVal : LevelCompletionExtendsSmoothData)
    (hPre : LevelCompletionGlobalAxioms) (hRP : RealizationPerturbationAdmissible) (hP : P.IsQuaternionicUnitary)
    (ℛ : OrientedCompletedRealization 𝒟 J) (ℛ' : OrientedCompletedRealization 𝒟' J') {N N' : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (hN' : IsEquivariantPointwisePerturbation B N')
    (t t' : ℝ) (hNN : 𝒜.EqOnTargets (N t) (N' t')) (u₀ : B.configCocycle.smoothSections) (h₀ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (u₀.1 a x).snd = 0)
    (a : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1) ≃L[ℝ] ℛ'.scaledSystem.configScale.CompletedLevel (7 + 1)) (b : ℛ.scaledSystem.equationScale.CompletedLevel 7 ≃L[ℝ] ℛ'.scaledSystem.equationScale.CompletedLevel 7)
    (ha : ∀ u, a (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) = ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u) (hb : ∀ u, b (ℛ.scaledSystem.equationScale.toCompletedLevel 7 u) = ℛ'.scaledSystem.equationScale.toCompletedLevel 7 u)
    (h : ∀ u, ℛ'.scaledSystem.equation t' (u + u₀) = ℛ.scaledSystem.equation t u) (x : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) :
    ℛ'.gaugeSystem.fieldEquation t' (a x + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) + ℛ'.perturbationTerm N' t' (a x + ℛ'.scaledSystem.configScale.toCompletedLevel (7 + 1) u₀) =
      b (ℛ.gaugeSystem.fieldEquation t x + ℛ.perturbationTerm N t x) := by
  have c1 := continuous_fieldEquation_add_perturbationTerm hV hPre hRP hP ℛ hN t
  have c2 := continuous_fieldEquation_add_perturbationTerm hV hPre hRP hP ℛ' hN' t'
  refine affine_apply_eq_of_denseRange _ _ (hE _ ℛ.scaledSystem.configScale _ ℛ.scaledSystem.configScale (7 + 1) (7 + 1)).2.2.1 a b ha u₀ _ _ c1 c2 (fun u => ?_) x
  · obtain ⟨y, hy⟩ := exists_section_perturbation_comp hK hC hP ℛ hN t u
    have hy' : ∀ i, ∀ x ∈ 𝒜.chartTarget i, y.1 i x = N' t' i x ((u + u₀).1 i x).snd := fun i x hx => by
      have : ((u + u₀).1 i x).snd = (u.1 i x).snd := by
        show (u.1 i x + u₀.1 i x).snd = _
        rw [WithLp.add_snd, h₀ i x hx, add_zero]
      rw [this, hy i x hx, hNN i hx]
    have e1 := congrArg₂ (· + ·) (fieldEquation_gaugeFixing_toCompletedLevel hE hV hVal hP ℛ t u).1 (perturbationTerm_toCompletedLevel hE hK hNe hP ℛ hN t u y hy)
    have e2 := congrArg₂ (· + ·) (fieldEquation_gaugeFixing_toCompletedLevel hE hV hVal hP ℛ' t' (u + u₀)).1
      (perturbationTerm_toCompletedLevel hE hK hNe hP ℛ' hN' t' _ y hy')
    refine e2.trans (Eq.trans ?_ (congrArg b e1).symm)
    refine Eq.trans ?_ (b.map_add _ _).symm
    exact congrArg₂ (· + ·) ((congrArg _ (h u)).trans (hb _).symm)
      ((congrArg Neg.neg (hb y).symm).trans (b.map_neg _).symm)
end RealizationIsomorphism
end MonopoleEquations
