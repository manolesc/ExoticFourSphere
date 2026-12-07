import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SecondOrderEllipticNeg
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SecondOrderEllipticAdjoint
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SecondOrderEllipticRegularity

section
variable {A B C : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
  [InnerProductSpace ℝ B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
theorem inner_eq_inner_fst_fst_of_rest_eq_zero (v w : OrthogonalSum (OrthogonalSum A B) C) (ξ : A) (h1 : v.fst.fst = ξ)
    (h2 : (WithLp.toLp 2 (v.fst.snd, v.snd) : OrthogonalSum B C) = 0) : ⟪v, w⟫ = ⟪ξ, w.fst.fst⟫ := by
  have e1 : v.fst.snd = 0 := by simpa using congrArg (fun p : OrthogonalSum B C => p.fst) h2
  have e2 : v.snd = 0 := by simpa using congrArg (fun p : OrthogonalSum B C => p.snd) h2
  simp [WithLp.prod_inner_apply, e1, e2, h1]
theorem inner_eq_inner_rest_of_fst_fst_eq_zero (v w : OrthogonalSum (OrthogonalSum A B) C) (y : OrthogonalSum B C) (h1 : v.fst.fst = 0)
    (h2 : (WithLp.toLp 2 (v.fst.snd, v.snd) : OrthogonalSum B C) = y) :
    ⟪w, v⟫ = ⟪(WithLp.toLp 2 (w.fst.snd, w.snd) : OrthogonalSum B C), y⟫ := by
  subst h2
  simp [WithLp.prod_inner_apply, h1]
end

theorem hasEllipticRegularity_codiff_comp_diff_and_ker_eq [Fact DeformationOperatorSplitting] [Fact FirstOrderSymmetricIsElliptic] [Fact OperatorTimesAdjointHypoelliptic] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact HypoellipticConsequences]
    [Fact ContinuousExtensionProperties] [Fact BundleCocyclesOrthogonal] [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact LocalOperatorsExist] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V)
    (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (𝒮 : B.ScaledSystem) (hg : 𝒟.IsGeometric 𝒮) (t : ℝ)
    (u : B.configCocycle.smoothSections) :
    InnerProductScale.HasEllipticRegularity 𝒮.infinitesimalScale 𝒮.infinitesimalScale 2 (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) ∧ InnerProductScale.algebraicIndex (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) = 0 ∧
      LinearMap.ker (𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u) = LinearMap.ker (𝒮.infinitesimalAction t u) := by
  obtain ⟨hWv, T, Ts, pL, pY, iL, iY, hTd, hTsd, hadj, -, hpLT, hpYT, hTsiL, dpL, dpY, diL, diY, dDFd,
    hpt, hs, hL, hY⟩ := (Fact.out : DeformationOperatorSplitting) X 𝒜 r s V P hP B 𝒟 𝒮 hg t u
  have KV := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have cxX := (Fact.out : ExistsCoordinateScale) X 𝒜 (ConfigurationFibre r s V) B.configCocycle KV.1
  have cxW := (Fact.out : ExistsCoordinateScale) X 𝒜 _ ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) hWv
  have cxL := (Fact.out : ExistsCoordinateScale) X 𝒜 _ B.adjointCocycle KV.2.2.1
  have cxY := (Fact.out : ExistsCoordinateScale) X 𝒜 (EquationFibre r s V) B.equationCocycle KV.2.1
  obtain ⟨τX, cτX, lτX⟩ := cxX.1 (𝒟.metric t).frameGeometry
  obtain ⟨τW, cτW, lτW⟩ := cxW.1 (𝒟.metric t).frameGeometry
  obtain ⟨τL, cτL, lτL⟩ := cxL.1 (𝒟.metric t).frameGeometry
  obtain ⟨τY, cτY, lτY⟩ := cxY.1 (𝒟.metric t).frameGeometry
  have hadj' : ∀ u v, τW.innerForm 0 (T u) v = τX.innerForm 0 u (Ts v) := fun u v => by
    rw [lτW (T u) v, lτX u (Ts v)]; exact hadj u v
  obtain ⟨gX, gW, hEll, -⟩ := (Fact.out : FirstOrderSymmetricIsElliptic) X 𝒜 (ConfigurationFibre r s V) B.configCocycle KV.1 _ _ hWv (𝒟.metric t).frameGeometry
    τX τW cτX cτW lτX lτW T Ts hTd hTsd hadj'
  have gL : τL.IsAdmissible := ⟨((Fact.out : CoordinateScaleCompactInjective) X 𝒜 _ B.adjointCocycle KV.2.2.1 τL cτL).1,
    ((Fact.out : CoordinateScaleCompactInjective) X 𝒜 _ B.adjointCocycle KV.2.2.1 τL cτL).2,
    (Fact.out : CoordinateScaleComplete) X 𝒜 _ B.adjointCocycle KV.2.2.1 τL cτL⟩
  have MA := (Fact.out (p := IntegralPropertiesHold)) (𝒟.metric t).frameGeometry
  have ipL : ∀ ξ w, τW.innerForm 0 (iL ξ) w = τL.innerForm 0 ξ (pL w) := by
    intro ξ w
    rw [lτW, lτL]; apply MA.integral_congr; intro a x hx; dsimp only
    have h1 : ((iL ξ).1 a x).fst.fst = ξ.1 a x := by rw [← (hpt (iL ξ) a x hx).1, (hL ξ).1]
    have h2 := (hpt (iL ξ) a x hx).2
    rw [(hL ξ).2] at h2
    rw [(hpt w a x hx).1]
    exact inner_eq_inner_fst_fst_of_rest_eq_zero _ _ _ h1 (by rw [← h2]; rfl)
  have ipY : ∀ w y, τW.innerForm 0 w (iY y) = τY.innerForm 0 (pY w) y := by
    intro w y
    rw [lτW, lτY]; apply MA.integral_congr; intro a x hx; dsimp only
    have h1 : ((iY y).1 a x).fst.fst = 0 := by rw [← (hpt (iY y) a x hx).1, (hY y).2]; rfl
    have h2 : (WithLp.toLp 2 (((iY y).1 a x).fst.snd, ((iY y).1 a x).snd) : EquationFibre r s V) = y.1 a x := by
      rw [← (hpt (iY y) a x hx).2, (hY y).1]
    rw [(hpt w a x hx).2]
    exact inner_eq_inner_rest_of_fst_fst_eq_zero _ _ _ h1 h2
  have hd : ∀ ξ, Ts (iL ξ) = -(𝒮.infinitesimalAction t u ξ) := fun ξ => by
    rw [← LinearMap.comp_apply Ts iL, hTsiL, LinearMap.neg_apply]
  have hDF : ∀ v, pY (T v) = 𝒮.linearizedEquation t u v := fun v => by rw [← LinearMap.comp_apply pY T, hpYT]
  have hsub : ∀ w, w - iL (pL w) = iY (pY w) := fun w => sub_eq_iff_eq_add'.2 (hs w).symm
  have cdW := (Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 _ ((B.adjointCocycle.orthogonalSum (B.selfDualCocycle B.adjointCocycle)).orthogonalSum B.negativeActionCocycle) hWv
  have cdL := (Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 _ B.adjointCocycle KV.2.2.1
  have cdY := (Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 (EquationFibre r s V) B.equationCocycle KV.2.1
  have biL : ∀ k, τL.IsBoundedLinear τW k k iL := fun k => (cdL _ _ hWv τL τW cτL cτW iL k).2.1 diL
  have bpL : ∀ k, τW.IsBoundedLinear τL k k pL := fun k => (cdW _ B.adjointCocycle KV.2.2.1 τW τL cτW cτL pL k).2.1 dpL
  have bpY : ∀ k, τW.IsBoundedLinear τY k k pY := fun k => (cdW _ B.equationCocycle KV.2.1 τW τY cτW cτY pY k).2.1 dpY
  have biY : ∀ k, τY.IsBoundedLinear τW k k iY := fun k => (cdY _ _ hWv τY τW cτY cτW iY k).2.1 diY
  have bDFd : ∀ k, τL.IsBoundedLinear τY k k (𝒮.linearizedEquation t u ∘ₗ 𝒮.infinitesimalAction t u) := fun k =>
    (cdL _ B.equationCocycle KV.2.1 τL τY cτL cτY _ k).2.1 dDFd
  have ord : InnerProductScale.IsOrderZeroWithAdjoint τL τW iL pL := ⟨ipL, biL, bpL⟩
  have e1 : T ∘ₗ Ts ∘ₗ iL - iL ∘ₗ pL ∘ₗ T ∘ₗ Ts ∘ₗ iL = -(iY ∘ₗ (𝒮.linearizedEquation t u ∘ₗ 𝒮.infinitesimalAction t u)) := by
    refine LinearMap.ext fun ξ => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply]
    rw [hsub, hDF, hd, map_neg, map_neg]
  have h1 : ∀ k, τL.IsBoundedLinear τW (k + 1) k (T ∘ₗ Ts ∘ₗ iL - iL ∘ₗ pL ∘ₗ T ∘ₗ Ts ∘ₗ iL) := fun k => by
    rw [e1]; exact isBoundedLinear_succ_left (isBoundedLinear_neg (isBoundedLinear_comp (bDFd k) (biY k)))
  set R0 := pL ∘ₗ T ∘ₗ Ts ∘ₗ iY with hR0
  have e2 : pL ∘ₗ T ∘ₗ Ts - pL ∘ₗ T ∘ₗ Ts ∘ₗ iL ∘ₗ pL = R0 ∘ₗ pY := by
    refine LinearMap.ext fun w => ?_
    simp only [hR0, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [← map_sub, ← map_sub, ← map_sub, hsub]
  have hadjS : ∀ ξ y, τY.innerForm 0 ((𝒮.linearizedEquation t u ∘ₗ 𝒮.infinitesimalAction t u) ξ) y = τL.innerForm 0 ξ ((-R0) y) := by
    intro ξ y
    exact inner_comp_eq_inner_neg_adjoint_comp τL τW τX τY iL pL iY pY T Ts (𝒮.linearizedEquation t u) (𝒮.infinitesimalAction t u) ipL ipY hadj' hDF hd ξ y
  have dR : IsZerothOrderDiffOp (-R0) :=
    orderZero_of_l2Adjoint_orderZero KV.2.2.1 KV.2.1 (𝒟.metric t).frameGeometry τL τY lτL lτY _ (-R0) dDFd hadjS
  have bR : ∀ k, τY.IsBoundedLinear τL k k (-R0) := fun k => (cdY _ B.adjointCocycle KV.2.2.1 τY τL cτY cτL _ k).2.1 dR
  have h2 : ∀ k, τW.IsBoundedLinear τL (k + 1) k (pL ∘ₗ T ∘ₗ Ts - pL ∘ₗ T ∘ₗ Ts ∘ₗ iL ∘ₗ pL) := fun k => by
    have := isBoundedLinear_comp (bpY k) (isBoundedLinear_neg (bR k))
    rw [neg_neg] at this
    rw [e2]; exact isBoundedLinear_succ_left this
  obtain ⟨hH, hind, hker⟩ := (Fact.out : OperatorTimesAdjointHypoelliptic) _ τX _ τW _ τL T Ts iL pL gX gW gL hEll ord
    (fun ξ => (hL ξ).1) h1 h2
  have hδd : 𝒮.sliceOperator t u ∘ₗ 𝒮.infinitesimalAction t u = -(pL ∘ₗ T ∘ₗ Ts ∘ₗ iL) := by
    rw [← hpLT]
    refine LinearMap.ext fun ξ => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, hd, map_neg, neg_neg]
  have eqL := cxL.2 τL 𝒮.infinitesimalScale cτL hg.infinitesimalScale_isEquivalent
  refine ⟨?_, ?_, ?_⟩
  · rw [hδd]
    exact (((Fact.out : HypoellipticConsequences) _ τL _ τL 2 _ gL gL (hasEllipticRegularity_neg hH)).2.2.2.2.2.2 𝒮.infinitesimalScale 𝒮.infinitesimalScale eqL eqL).2.2
  · rw [hδd, algebraicIndex_neg, hind]
  · rw [hδd]; exact ker_neg_eq_ker_of_ker_eq_ker_neg _ _ _ hker hTsiL

end SecondOrderEllipticRegularity

theorem sliceActionHypoelliptic [Fact DeformationOperatorSplitting] [Fact FirstOrderSymmetricIsElliptic] [Fact OperatorTimesAdjointHypoelliptic] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact HypoellipticConsequences]
    [Fact ContinuousExtensionProperties] [Fact BundleCocyclesOrthogonal] [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact LocalOperatorsExist] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] : SliceActionHypoelliptic := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hg t u
  exact SecondOrderEllipticRegularity.hasEllipticRegularity_codiff_comp_diff_and_ker_eq X 𝒜 r s V P hP B 𝒟 𝒮 hg t u

instance instFactSliceActionHypoelliptic
    [Fact DeformationOperatorSplitting] [Fact FirstOrderSymmetricIsElliptic] [Fact OperatorTimesAdjointHypoelliptic] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact HypoellipticConsequences]
    [Fact ContinuousExtensionProperties] [Fact BundleCocyclesOrthogonal] [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact LocalOperatorsExist] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] : Fact SliceActionHypoelliptic := ⟨sliceActionHypoelliptic⟩

end MonopoleEquations
