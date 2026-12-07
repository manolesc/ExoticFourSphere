import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointwisePerturbationFibres
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FieldEquationDeformationOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationDegreeSign

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}
  {J : Set ℝ}

theorem fderiv_superpositionOperator_comp_snd [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (ℛ : OrientedCompletedRealization 𝒟 J)
    {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) :
    IsSuperpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale (7 + 1) (fun t a y (w : ConfigurationFibre r s V) => N t a y w.snd)
      (superpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale (7 + 1) (fun t a y (w : ConfigurationFibre r s V) => N t a y w.snd)) ∧
    ∀ t (u v : B.configCocycle.smoothSections) (v' : B.equationCocycle.smoothSections),
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, v'.1 a x = fderiv ℝ (N t a x) ((u.1 a x).snd) ((v.1 a x).snd)) →
      fderiv ℝ (superpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale (7 + 1) (fun t a y (w : ConfigurationFibre r s V) => N t a y w.snd) t)
        (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) v) = ℛ.scaledSystem.equationScale.toCompletedLevel (7 + 1) v' := by
  have hK := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hNem := (Fact.out : SmoothCompositionDifferentiable) X 𝒜 (ConfigurationFibre r s V) B.configCocycle hK.1 (EquationFibre r s V) B.equationCocycle hK.2.1
    ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale ℛ.isGeometric.configScale_isEquivalentToCoordinateNorm ℛ.isGeometric.equationScale_isEquivalentToCoordinateNorm _ (isFib_comp_snd hN) (7 + 1) (by norm_num)
  exact ⟨hNem.1, fun t u v v' hv' => hNem.2.2 t u v v'
    (fun a x hx => by rw [hv' a x hx]; exact (fderiv_perturbation_comp_snd hN t a x hx _ _).symm)⟩

theorem hasFDerivAt_perturbation [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (ℛ : OrientedCompletedRealization 𝒟 J)
    {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ) (x : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) :
    HasFDerivAt (ℛ.perturbationTerm N t)
      (-((ℛ.scaledSystem.equationScale.inclusion (7 + 1) 7) ∘L fderiv ℝ
        (superpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale (7 + 1) (fun t a y (w : ConfigurationFibre r s V) => N t a y w.snd) t) x)) x := by
  have hnd : DifferentiableAt ℝ
      (superpositionOperator ℛ.scaledSystem.configScale ℛ.scaledSystem.equationScale (7 + 1) (fun t a y (w : ConfigurationFibre r s V) => N t a y w.snd) t) x :=
    (((fderiv_superpositionOperator_comp_snd hP ℛ hN).1.1.differentiable (by simp)) (t, x)).comp _
      ((differentiableAt_const t).prodMk differentiableAt_id)
  exact ((ℛ.scaledSystem.equationScale.inclusion (7 + 1) 7).hasFDerivAt.comp _ hnd.hasFDerivAt).neg

theorem perturbedSystem_deformationOperator_apply [Fact SmoothCompositionDifferentiable] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties]
    (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ)
    (u v : B.configCocycle.smoothSections) (v' : B.equationCocycle.smoothSections)
    (hv' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, v'.1 a x = fderiv ℝ (N t a x) ((u.1 a x).snd) ((v.1 a x).snd)) :
    (ℛ.perturbedSystem N univ).deformationOperator t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) v) =
      (ℛ.scaledSystem.equationScale.toCompletedLevel 7 (ℛ.scaledSystem.linearizedEquation t u v - v'), ℛ.scaledSystem.infinitesimalScale.toCompletedLevel 7 (ℛ.scaledSystem.sliceOperator t u v)) := by
  have hE : ContinuousExtensionProperties := Fact.out
  have hV : ℛ.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric
  have hVu := ((Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ ℛ.scaledSystem hV 7 le_rfl J ℛ.gaugeGroup ℛ.gaugeSystem ℛ.gaugeGroupValue ℛ.isLevelCompletion).2.2.2.2 t u
  have hD := (fderiv_superpositionOperator_comp_snd hP ℛ hN).2 t u v v' hv'
  exact deformationOperator_withFieldEquation_add_apply ℛ.scaledSystem hE ℛ.isLevelCompletion (ℛ.perturbationTerm N) _ t u v _ (hasFDerivAt_perturbation hP ℛ hN t _) hVu.2.2.1 hVu.2.2.2.1
    hVu.2.2.2.2.2.1 hVu.2.2.2.2.2.2 v' (neg_inclusion_comp_apply_of_eq hE ℛ.scaledSystem.equationScale _ _ v' hD)

theorem exists_deformationOperator_adjoint_splitting [Fact DeformationOperatorSplitting] (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (𝒮 : B.ScaledSystem) (hg : 𝒟.IsGeometric 𝒮) (t : ℝ)
    (u : B.configCocycle.smoothSections) : B.gaugeFixedEquationCocycle.IsOrthogonalCocycle ∧
  ∃ (T : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections) (Ts : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (pL : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections)
    (pY : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections) (iL : B.adjointCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections) (iY : B.equationCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections),
    IsAnticommutingSymbolOp (𝒟.metric t).frameGeometry T ∧ IsAnticommutingSymbolOp (𝒟.metric t).frameGeometry Ts ∧
    (∀ v w, (𝒟.metric t).frameGeometry.integral (fun a x => ⟪(T v).1 a x, w.1 a x⟫) =
      (𝒟.metric t).frameGeometry.integral fun a x => ⟪v.1 a x, (Ts w).1 a x⟫) ∧
    (∀ v a, ∀ x ∈ 𝒜.chartTarget a, (T v).1 a x =
      P.deformationOperator (𝒟.coupling t) ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) (v.1 a) x) ∧
    pL ∘ₗ T = 𝒮.sliceOperator t u ∧ pY ∘ₗ T = 𝒮.linearizedEquation t u ∧ Ts ∘ₗ iL = -𝒮.infinitesimalAction t u ∧
    IsZerothOrderDiffOp pL ∧ IsZerothOrderDiffOp pY ∧ IsZerothOrderDiffOp iL ∧ IsZerothOrderDiffOp iY ∧ IsZerothOrderDiffOp (𝒮.linearizedEquation t u ∘ₗ 𝒮.infinitesimalAction t u) ∧
    (∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst ∧
      (pY w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd)) ∧
    (∀ w, iL (pL w) + iY (pY w) = w) ∧ (∀ ξ, pL (iL ξ) = ξ ∧ pY (iL ξ) = 0) ∧
    ∀ y, pY (iY y) = y ∧ pL (iY y) = 0 :=
  (Fact.out : DeformationOperatorSplitting) X 𝒜 r s V P hP B 𝒟 𝒮 hg t u

theorem perturbedSystem_deformationOperator_eq_of_splitting [Fact SmoothCompositionDifferentiable] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties]
    (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ)
    (u : B.configCocycle.smoothSections) (σW : InnerProductScale B.gaugeFixedEquationCocycle.smoothSections) (pL : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections) (pY : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hpt : ∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst ∧
      (pY w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd))
    (hbY : σW.IsBoundedLinear ℛ.scaledSystem.equationScale 7 7 pY) (hbL : σW.IsBoundedLinear ℛ.scaledSystem.infinitesimalScale 7 7 pL)
    (e : σW.CompletedLevel 7 ≃L[ℝ] (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7))
    (he : ∀ x, e x = (σW.continuousExtension ℛ.scaledSystem.equationScale 7 7 pY x, σW.continuousExtension ℛ.scaledSystem.infinitesimalScale 7 7 pL x))
    (TN : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections) (hTN : (𝒟.metric t).IsDeformationOperator (𝒟.coupling t) (N t) (𝒟.configuration t u.1) TN)
    (Tf : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections) (pL0 : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections) (pY0 : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hTf : ∀ v a, ∀ x ∈ 𝒜.chartTarget a, (Tf v).1 a x =
      P.deformationOperator (𝒟.coupling t) ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) (v.1 a) x)
    (hpL0T : pL0 ∘ₗ Tf = ℛ.scaledSystem.sliceOperator t u) (hpY0T : pY0 ∘ₗ Tf = ℛ.scaledSystem.linearizedEquation t u)
    (hpt0 : ∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL0 w).1 a x = (w.1 a x).fst.fst ∧
      (pY0 w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd)) :
    (ℛ.perturbedSystem N univ).deformationOperator t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) =
      (e : σW.CompletedLevel 7 →L[ℝ] (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7)) ∘L ℛ.scaledSystem.configScale.continuousExtension σW (7 + 1) 7 TN := by
  have hE : ContinuousExtensionProperties := Fact.out
  have hpL : pL0 = pL := LinearMap.ext fun w => smoothSections_ext _ _ fun a x hx =>
    (hpt0 w a x hx).1.trans (hpt w a x hx).1.symm
  have hpY : pY0 = pY := LinearMap.ext fun w => smoothSections_ext _ _ fun a x hx =>
    (hpt0 w a x hx).2.trans (hpt w a x hx).2.symm
  have hw : ∀ v : B.configCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, (Tf v - TN v).1 a x =
      EquationFibre.toGaugeFixedEquationFibre (fderiv ℝ (N t a x) ((𝒟.configuration t u.1).matterField a x) ((v.1 a x).snd)) := by
    intro v a x hx
    rw [Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, hTf v a x hx, hTN v a x hx, sub_sub_cancel]
  have hL0 : ∀ v : B.configCocycle.smoothSections, pL (Tf v - TN v) = 0 := fun v => smoothSections_ext _ _ fun a x hx => by
    rw [(hpt _ a x hx).1, hw v a x hx, toGaugeFixedEquationFibre_fst_fst]; rfl
  have hLT : ∀ v : B.configCocycle.smoothSections, pL (TN v) = ℛ.scaledSystem.sliceOperator t u v := fun v => by
    have h1 : pL (Tf v) = ℛ.scaledSystem.sliceOperator t u v :=
      (congrArg (fun f => f (Tf v)) hpL).symm.trans (LinearMap.congr_fun hpL0T v)
    have h2 := hL0 v
    rw [map_sub, h1, sub_eq_zero] at h2
    exact h2.symm
  have hYT : ∀ v : B.configCocycle.smoothSections, pY (TN v) = ℛ.scaledSystem.linearizedEquation t u v - pY (Tf v - TN v) := fun v => by
    have h1 : pY (Tf v) = ℛ.scaledSystem.linearizedEquation t u v :=
      (congrArg (fun f => f (Tf v)) hpY).symm.trans (LinearMap.congr_fun hpY0T v)
    rw [map_sub, h1, sub_sub_cancel]
  have hv' : ∀ v : B.configCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, (pY (Tf v - TN v)).1 a x =
      fderiv ℝ (N t a x) ((u.1 a x).snd) ((v.1 a x).snd) := fun v a x hx => by
    rw [(hpt _ a x hx).2, hw v a x hx, toLp_toGaugeFixedEquationFibre]; rfl
  refine eq_equiv_comp_continuousExtension hE ℛ.scaledSystem.configScale σW _ e TN fun v => ?_
  exact (perturbedSystem_deformationOperator_apply hP ℛ hN t u v _ (hv' v)).trans
    ((congrArg₂ Prod.mk (congrArg (ℛ.scaledSystem.equationScale.toCompletedLevel 7) (hYT v).symm) (congrArg (ℛ.scaledSystem.infinitesimalScale.toCompletedLevel 7) (hLT v).symm)).trans
      (equiv_toCompletedLevel_eq_prod hE σW ℛ.scaledSystem.equationScale ℛ.scaledSystem.infinitesimalScale pY pL hbY hbL e he (TN v)).symm)

theorem perturbedSystem_deformationOperator_eq [Fact SmoothCompositionDifferentiable] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties] [Fact DeformationOperatorSplitting]
    (hP : QuaternionicRepresentation.IsQuaternionicUnitary P) (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (t : ℝ)
    (u : B.configCocycle.smoothSections) (σW : InnerProductScale B.gaugeFixedEquationCocycle.smoothSections) (pL : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.adjointCocycle.smoothSections) (pY : B.gaugeFixedEquationCocycle.smoothSections →ₗ[ℝ] B.equationCocycle.smoothSections)
    (hpt : ∀ w a, ∀ x ∈ 𝒜.chartTarget a, (pL w).1 a x = (w.1 a x).fst.fst ∧
      (pY w).1 a x = WithLp.toLp 2 ((w.1 a x).fst.snd, (w.1 a x).snd))
    (hbY : σW.IsBoundedLinear ℛ.scaledSystem.equationScale 7 7 pY) (hbL : σW.IsBoundedLinear ℛ.scaledSystem.infinitesimalScale 7 7 pL)
    (e : σW.CompletedLevel 7 ≃L[ℝ] (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7))
    (he : ∀ x, e x = (σW.continuousExtension ℛ.scaledSystem.equationScale 7 7 pY x, σW.continuousExtension ℛ.scaledSystem.infinitesimalScale 7 7 pL x))
    (TN : B.configCocycle.smoothSections →ₗ[ℝ] B.gaugeFixedEquationCocycle.smoothSections) (hTN : (𝒟.metric t).IsDeformationOperator (𝒟.coupling t) (N t) (𝒟.configuration t u.1) TN) :
    (ℛ.perturbedSystem N univ).deformationOperator t (ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u) =
      (e : σW.CompletedLevel 7 →L[ℝ] (ℛ.scaledSystem.equationScale.CompletedLevel 7 × ℛ.scaledSystem.infinitesimalScale.CompletedLevel 7)) ∘L ℛ.scaledSystem.configScale.continuousExtension σW (7 + 1) 7 TN := by
  obtain ⟨Tf, Ts, pL0, pY0, iL, iY, h⟩ := (exists_deformationOperator_adjoint_splitting hP ℛ.scaledSystem ℛ.isGeometric t u).2
  exact perturbedSystem_deformationOperator_eq_of_splitting hP ℛ hN t u σW pL pY hpt hbY hbL e he TN hTN Tf pL0 pY0 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1

end RealizationDegreeSign
end MonopoleEquations
