import MonopoleEquations.SectionSpacesAndFibreAlgebras.DerivAtZeroAtAllLevels
import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations.WordValueDeriv

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem smoothSections_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem firstOrderOperator_congr_of_eventuallyEq {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {u v : RealFourSpace → W} {x : RealFourSpace}
    (h : u =ᶠ[𝓝 x] v) : covariantFirstOrderOperator e Γ γ u x = covariantFirstOrderOperator e Γ γ v x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

omit [FiniteDimensional ℝ V] in
theorem adjointChiralCodiffOperator_congr_of_eqOn (e : Frame) (A : GaugePotential r s) {u v : RealFourSpace → DeformationTargetFiber r s V} {U : Set RealFourSpace} (hU : IsOpen U)
    (h : Set.EqOn u v U) {x : RealFourSpace} (hx : x ∈ U) : P.adjointChiralCodiffOperator e A u x = P.adjointChiralCodiffOperator e A v x := by
  have h0 : u =ᶠ[𝓝 x] v := Filter.eventually_of_mem (hU.mem_nhds hx) h
  have h1 : (fun y => (u y).fst) =ᶠ[𝓝 x] fun y => (v y).fst := h0.mono fun y hy => by simp only [hy]
  have h2 : (fun y => (u y).snd) =ᶠ[𝓝 x] fun y => (v y).snd := h0.mono fun y hy => by simp only [hy]
  simp only [QuaternionicRepresentation.adjointChiralCodiffOperator, QuaternionicRepresentation.chiralOperatorAdjoint, codiffSelfDualOperator, Pi.neg_apply, firstOrderOperator_congr_of_eventuallyEq _ _ _ h1, firstOrderOperator_congr_of_eventuallyEq _ _ _ h2]

theorem isValidConfiguration_configuration (hMet : HasSmoothOperations) (hG : DeformationOperatorGlobalProperties) (hP : P.IsQuaternionicUnitary) (t : ℝ) (u : B.configCocycle.smoothSections) :
    (𝒟.metric t).IsSmoothConfigurationSection (𝒟.configuration t u.1) := by
  have h := ((hG r s V X P 𝒜 B (𝒟.metric t) hP).2.2.2.2.2.2.1 u.1).1 u.2.1
  refine ⟨⟨(hMet (𝒟.metric t) (𝒟.coupling t) hP).isConnection_add_of_isSmoothSection (𝒟.isConnection_referencePotential t) h.1, h.2⟩, h.2, fun a x hx => ?_⟩
  show (u.1 a x).snd = 0
  rw [u.2.2 a x hx]; rfl

theorem coe_eq_wordValue_of_isWordValue (hMet : HasSmoothOperations) (hG : DeformationOperatorGlobalProperties) (hV : WordValuesAreSections) (hP : P.IsQuaternionicUnitary) {m : ℝ} (hm : 0 < m)
    {w : OperatorWord 𝒜 r s V} (hw : w.IsAdmissible B) {σX : InnerProductScale B.configCocycle.smoothSections} {σ : InnerProductScale B.positiveFieldCocycle.smoothSections}
    {F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections} (hF : 𝒟.IsWordValue m w σX σ F) (t : ℝ) (u : B.configCocycle.smoothSections) :
    (F t u).1 = (𝒟.metric t).wordValue m (𝒟.configuration t u.1) w := by
  have h := ((hV r s V X P 𝒜 B (𝒟.metric t) hP m _ hm (isValidConfiguration_configuration hMet hG hP t u)).1 w hw).1
  exact congrArg Subtype.val (smoothSections_ext (u := F t u) (v := ⟨_, h⟩) (hF.eqOn_wordValue t u))

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem eval_comp_eval_apply_of_mem_chartTarget {Dp : AffineFirstOrderOperator B.configCocycle.smoothSections B.positiveFieldCocycle.smoothSections B.negativeFieldCocycle.smoothSections} {Dm : AffineFirstOrderOperator B.configCocycle.smoothSections B.negativeFieldCocycle.smoothSections B.positiveFieldCocycle.smoothSections}
    (hD : 𝒟.IsDeformationOperatorPair Dp Dm) (t : ℝ) (u : B.configCocycle.smoothSections) (W : B.positiveFieldCocycle.smoothSections) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    (Dm.eval t u (Dp.eval t u W)).1 a x = P.adjointChiralCodiffOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a)
      (P.unperturbedDeformationOperator ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) (W.1 a)) x := by
  rw [hD.eval_negative_eqOn t u _ a hx]
  exact adjointChiralCodiffOperator_congr_of_eqOn _ _ (𝒜.chart a).open_target (hD.eval_positive_eqOn t u W a) hx

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem coupling_apply_eq_compositeOperatorDirectionalDeriv {Dp : AffineFirstOrderOperator B.configCocycle.smoothSections B.positiveFieldCocycle.smoothSections B.negativeFieldCocycle.smoothSections} {Dm : AffineFirstOrderOperator B.configCocycle.smoothSections B.negativeFieldCocycle.smoothSections B.positiveFieldCocycle.smoothSections}
    (hD : 𝒟.IsDeformationOperatorPair Dp Dm) (t : ℝ) (u v : B.configCocycle.smoothSections) (W : B.positiveFieldCocycle.smoothSections) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    (Dm.eval t u (Dp.coupling v W) + Dm.coupling v (Dp.eval t u W)).1 a x = P.compositeOperatorDirectionalDeriv ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a)
      (fun y => (v.1 a y).fst) (W.1 a) x := by
  show (Dm.eval t u (Dp.coupling v W)).1 a x + (Dm.coupling v (Dp.eval t u W)).1 a x = _
  rw [hD.eval_negative_eqOn t u _ a hx, hD.coupling_negative_apply v _ a x hx, hD.eval_positive_eqOn t u W a hx]
  unfold QuaternionicRepresentation.compositeOperatorDirectionalDeriv
  congr 1
  exact adjointChiralCodiffOperator_congr_of_eqOn _ _ (𝒜.chart a).open_target (fun y hy => hD.coupling_positive_apply v W a y hy) hx

theorem deriv_wordValue_eq_shiftedCompositeOperatorInverse (hE : ContinuousExtensionProperties) (hMet : HasSmoothOperations) (hG : DeformationOperatorGlobalProperties) (hV : WordValuesAreSections) (hGr : ShiftedInverseCharacterization) (hD : ExistsDeformationOperators) (hCo : ExistsCoordinateScale)
    (hP : P.IsQuaternionicUnitary) {m : ℝ} (hm : 0 < m)
    {w : OperatorWord 𝒜 r s V} (hw : w.IsAdmissible B) (hne : w ≠ .field) {σX : InnerProductScale B.configCocycle.smoothSections} {σ : InnerProductScale B.positiveFieldCocycle.smoothSections}
    (cX : IsEquivalentToCoordinateNorm σX) (cσ : IsEquivalentToCoordinateNorm σ)
    {F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections} (hF : 𝒟.IsWordValue m w σX σ F) (t : ℝ) (u v : B.configCocycle.smoothSections)
    {F' : B.positiveFieldCocycle.smoothSections} (hF' : HasDerivAtZeroAtAllLevels σ (fun τ => F t (u + τ • v)) F')
    {G : ℝ → B.positiveFieldCocycle.smoothSections} {G' : B.positiveFieldCocycle.smoothSections} (hG' : HasDerivAtZeroAtAllLevels σ G G')
    (hsrc : ∀ τ a, ∀ x ∈ 𝒜.chartTarget a, (G τ).1 a x = w.sourceTerm P ((𝒟.metric t).wordValue m (𝒟.configuration t (u + τ • v).1)) a x)
    (φ : 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (hφ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, φ a x = G'.1 a x - P.compositeOperatorDirectionalDeriv ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a)
      (fun y => (v.1 a y).fst) ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w a) x) :
    F'.1 = (𝒟.metric t).shiftedCompositeOperatorInverse m (𝒟.configuration t u.1).potential φ := by
  obtain ⟨-, hWneg, Dp, Dm, hDD, hval⟩ := hD X 𝒜 r s V P hP B 𝒟
  obtain ⟨σ', cσ', -⟩ := (hCo X 𝒜 _ B.negativeFieldCocycle hWneg).1 (𝒟.metric t).frameGeometry
  obtain ⟨vp, vm⟩ := hval σX σ σ' cX cσ cσ'
  have key := smul_add_eval_eval_eq_sub_of_deriv hE vp vm m t u v hF' hG' fun τ => smoothSections_ext fun a x hx => by
    have h := (((hV r s V X P 𝒜 B (𝒟.metric t) hP m _ hm (isValidConfiguration_configuration hMet hG hP t (u + τ • v))).1 w hw).2.2.1 hne).2.2
      a x hx
    rw [hsrc τ a x hx, ← h, ← coe_eq_wordValue_of_isWordValue hMet hG hV hP hm hw hF, ← eval_comp_eval_apply_of_mem_chartTarget hDD t _ _ a hx]
    rfl
  simp only [zero_smul, add_zero] at key
  refine ((hGr r s V X P 𝒜 B (𝒟.metric t) hP m _ hm (isValidConfiguration_configuration hMet hG hP t u).1.isConnection).1 φ F'.1 ⟨F'.2, fun a x hx => ?_⟩).1
  rw [hφ a x hx, ← coe_eq_wordValue_of_isWordValue hMet hG hV hP hm hw hF, ← eval_comp_eval_apply_of_mem_chartTarget hDD t _ _ a hx, ← coupling_apply_eq_compositeOperatorDirectionalDeriv hDD t u v _ a hx]
  exact congrArg (fun z : B.positiveFieldCocycle.smoothSections => z.1 a x) key

theorem exists_isTameBilinear_of_pointwise (hMk : LocalOperatorsExist) (hB : CoordinateScaleBilinearBounds) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (β : W →L[ℝ] W →L[ℝ] W)
    (hβ : ∀ u v, κ.IsSmoothSection u → κ.IsSmoothSection v → κ.IsSmoothSection fun a x => β (u a x) (v a x))
    {σ : InnerProductScale κ.smoothSections} (cσ : IsEquivalentToCoordinateNorm σ) :
    ∃ Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] κ.smoothSections, σ.IsTameBilinear σ σ Q ∧
      ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (Q u v).1 a x = β (u.1 a x) (v.1 a x) := by
  choose q hq using fun u v : κ.smoothSections => (hMk X 𝒜 W κ hκ W κ hκ).2.1 _ (hβ u.1 v.1 u.2.1 v.2.1)
  have hq' : ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (q u v).1 a x = β (u.1 a x) (v.1 a x) := fun u v a x hx => hq u v a hx
  let Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] κ.smoothSections := LinearMap.mk₂ ℝ q
    (fun u u' v => smoothSections_ext fun a x hx => by simp [hq' _ _ a x hx])
    (fun c u v => smoothSections_ext fun a x hx => by simp [hq' _ _ a x hx])
    (fun u v v' => smoothSections_ext fun a x hx => by simp [hq' _ _ a x hx])
    (fun c u v => smoothSections_ext fun a x hx => by simp [hq' _ _ a x hx])
  exact ⟨Q, hB X 𝒜 W κ hκ W κ hκ W κ hκ σ σ σ cσ cσ cσ Q
    ⟨fun _ _ => β, fun _ => contDiffOn_const, hq'⟩, hq'⟩

theorem exists_isBoundedLinear_of_pointwise (hMk : LocalOperatorsExist) (hB : CoordinateScaleDifferentialBounds) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (L : 𝒜.LocalFamily (W →L[ℝ] W)) (hL : 𝒜.IsSmooth L)
    (hβ : ∀ u, κ.IsSmoothSection u → κ.IsSmoothSection fun a x => L a x (u a x))
    {σ : InnerProductScale κ.smoothSections} (cσ : IsEquivalentToCoordinateNorm σ) :
    ∃ K : κ.smoothSections →ₗ[ℝ] κ.smoothSections, (∀ k, ∃ j, σ.IsBoundedLinear σ j k K) ∧
      ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = L a x (u.1 a x) := by
  obtain ⟨K, hK⟩ := (hMk X 𝒜 W κ hκ W κ hκ).2.2.1 (fun u a x => L a x (u a x))
    (fun u => hβ u.1 u.2.1) (fun u v a x _ => by simp) (fun c u a x _ => by simp)
  have hK' : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (K u).1 a x = L a x (u.1 a x) := fun u a x hx => hK u a hx
  exact ⟨K, fun k => ⟨k, (hB X 𝒜 W κ hκ W κ hκ σ σ cσ cσ K k).2.1 ⟨L, hL, hK'⟩⟩, hK'⟩

end MonopoleEquations.WordValueDeriv
