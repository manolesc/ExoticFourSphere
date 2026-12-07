import MonopoleEquations.ProductDecompositionDegree.LinearizationCompletionExt
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.LinearizedDeformationComplex
open MonopoleEquations InnerProductScale

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']

theorem pointwise_comp_self_eq_neg_one (hE : ContinuousExtensionProperties) (hM : LocalOperatorsExist) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} {j : ℕ}
    {ρ : W →L[ℝ] W} (hρ : ρ * ρ = -1) {J : σ.CompletedLevel j →L[ℝ] σ.CompletedLevel j} (hJ : ExtendsFibreMap σ σ j j ρ J) :
    J ∘L J = -1 := by
  refine continuousLinearMap_ext_of_comp_toCompletedLevel hE σ j fun u => ?_
  obtain ⟨v, hv, e1⟩ := hJ u
  obtain ⟨w, hw, e2⟩ := hJ v
  have hw' : w = -u := smoothSections_ext_of_eqOnTargets hM hκ fun a x hx => by
    have h1 := hw a hx
    have h2 := hv a hx
    simp only at h1 h2
    rw [h1, h2]
    have := congrArg (fun L : W →L[ℝ] W => L (u.1 a x)) hρ
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.one_apply] at this
    rw [this]; rfl
  rw [ContinuousLinearMap.comp_apply, e1, e2, hw', map_neg, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.one_apply]

theorem pairing_apply_pointwise_eq_of_isometry (hE : ContinuousExtensionProperties) (hMA : IntegralPropertiesHold) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {σ : InnerProductScale κ.smoothSections} {j : ℕ}
    {ρ : W →L[ℝ] W} (hρ : ∀ v w, ⟪ρ v, ρ w⟫ = ⟪v, w⟫) {J : σ.CompletedLevel j →L[ℝ] σ.CompletedLevel j} (hJ : ExtendsFibreMap σ σ j j ρ J)
    {ip : σ.CompletedLevel j →L[ℝ] σ.CompletedLevel j →L[ℝ] ℝ} (hip : ExtendsScaledL2Inner G σ j j 1 ip) : ∀ x y, ip (J x) (J y) = ip x y := by
  refine eq_of_continuous_uncurry_of_comp_toCompletedLevel hE σ σ j j (f := fun x y => ip (J x) (J y)) (g := fun x y => ip x y) ?_ ?_ ?_
  · exact ip.continuous₂.comp ((J.continuous.comp continuous_fst).prodMk (J.continuous.comp continuous_snd))
  · exact ip.continuous₂
  · intro u v
    obtain ⟨u', hu', e1⟩ := hJ u
    obtain ⟨v', hv', e2⟩ := hJ v
    rw [e1, e2, hip, hip]
    congr 1
    refine (hMA G).integral_congr fun a x hx => ?_
    have h1 := hu' a hx
    have h2 := hv' a hx
    simp only at h1 h2 ⊢
    rw [h1, h2, hρ]

theorem pairing_codifferential_eq_inner_neg_covariantDeriv (hE : ContinuousExtensionProperties) (hMA : IntegralPropertiesHold) (hparts : IntegrationByPartsIdentities) (hCA : HasSmoothSectionCalculus) (hCo : HasMetricConnectionCalculus)
    (hDD : CodiffSelfDualIdentities) (G : OrthonormalFrameMetric 𝒜)
    {κb : TransitionCocycle 𝒜 (CotangentTensor ℝ)} (hκb : κb = (TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G) {σb : InnerProductScale κb.smoothSections}
    {σl : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections}
    {dS : σb.CompletedLevel (7 + 1) →L[ℝ] σl.CompletedLevel 7} {d0 : σl.CompletedLevel (7 + 2) →L[ℝ] σb.CompletedLevel (7 + 1)}
    {prb : σl.CompletedLevel 7 →L[ℝ] σl.CompletedLevel (7 + 2) →L[ℝ] ℝ} {ipb : σb.CompletedLevel (7 + 1) →L[ℝ] σb.CompletedLevel (7 + 1) →L[ℝ] ℝ}
    (hdS : ExtendsLocalOperator σb σl (7 + 1) 7 (fun u a x => (codiffSelfDualOperator (G.frame a) (0 : Connection ℝ) (u a) x).fst) dS)
    (hd0 : ExtendsLocalOperator σl σb (7 + 2) (7 + 1) (fun u a x => -covariantDeriv (G.frame a) (0 : Connection ℝ) (u a) x) d0)
    (hprb : ExtendsScaledL2Inner G σl 7 (7 + 2) (-1) prb) (hipb : ExtendsScaledL2Inner G σb (7 + 1) (7 + 1) 1 ipb) :
    ∀ b f, prb (dS b) f = ipb b (d0 f) := by
  subst hκb
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := (hCA G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hcn : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection G 0 := (hCo G).2.1
  refine eq_of_continuous_uncurry_of_comp_toCompletedLevel hE σb σl (7 + 1) (7 + 2) (f := fun b f => prb (dS b) f) (g := fun b f => ipb b (d0 f))
    ?_ ?_ ?_
  · exact prb.continuous₂.comp ((dS.continuous.comp continuous_fst).prodMk continuous_snd)
  · exact ipb.continuous₂.comp (continuous_fst.prodMk (d0.continuous.comp continuous_snd))
  · intro b f
    obtain ⟨w, hw, e1⟩ := hdS b
    obtain ⟨v, hv, e2⟩ := hd0 f
    rw [e1, e2, hprb, hipb]
    have hI := (hparts G (TransitionCocycle.trivial 𝒜 ℝ) 0 htv hcn).1 f.1 b.1 f.2.1 b.2.1
    have c1 : G.integral (fun a x => ⟪w.1 a x, f.1 a x⟫) =
        -1 * G.integral (fun a x => ⟪f.1 a x, divergence (G.frame a) ((0 : Fin 𝒜.numCharts → Connection ℝ) a) (b.1 a) x⟫) := by
      rw [← (hMA G).integral_const_mul]
      refine (hMA G).integral_congr fun a x hx => ?_
      have h1 := hw a hx
      simp only at h1 ⊢
      rw [h1, (hDD.firstOrderOperator_eq_divergence_antisymmetrize (G.frame a) (0 : Connection ℝ) (b.1 a) x).1, inner_neg_left, real_inner_comm]
      simp
    have c2 : G.integral (fun a x => ⟪b.1 a x, v.1 a x⟫) =
        -1 * G.integral (fun a x => ⟪covariantDeriv (G.frame a) ((0 : Fin 𝒜.numCharts → Connection ℝ) a) (f.1 a) x, b.1 a x⟫) := by
      rw [← (hMA G).integral_const_mul]
      refine (hMA G).integral_congr fun a x hx => ?_
      have h1 := hv a hx
      simp only at h1 ⊢
      rw [h1, inner_neg_right, real_inner_comm]
      simp
    rw [c1, c2, hI]; ring

theorem pairing_const_neg_one_const_one_pos (hMA : IntegralPropertiesHold) (G : OrthonormalFrameMetric 𝒜) [Nonempty X] {σl : InnerProductScale (TransitionCocycle.trivial 𝒜 ℝ).smoothSections}
    {prb : σl.CompletedLevel 7 →L[ℝ] σl.CompletedLevel (7 + 2) →L[ℝ] ℝ} (hprb : ExtendsScaledL2Inner G σl 7 (7 + 2) (-1) prb)
    {u v : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections} (hu : 𝒜.EqOnTargets u.1 1) (hv : 𝒜.EqOnTargets v.1 (-1)) :
    0 < prb (σl.toCompletedLevel 7 v) (σl.toCompletedLevel (7 + 2) u) := by
  rw [hprb]
  have c : G.integral (fun a x => ⟪v.1 a x, u.1 a x⟫) = -1 * G.integral (fun _ _ => (1 : ℝ)) := by
    rw [← (hMA G).integral_const_mul]
    refine (hMA G).integral_congr fun a x hx => ?_
    simp only [hu a hx, hv a hx, Pi.one_apply, Pi.neg_apply]
    simp
  have h1 : G.integral (fun _ _ => (1 : ℝ)) = G.frameVolumeMeasure.real Set.univ := by
    show ∫ p, (1 : ℝ) ∂G.frameVolumeMeasure = _
    simp
  have := (hMA G).isFiniteMeasure_volume
  have := (hMA G).isOpenPosMeasure_volume
  have hpos : 0 < G.frameVolumeMeasure.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos G.frameVolumeMeasure Set.univ_nonempty).ne' (measure_ne_top _ _)
  rw [c, h1]; nlinarith

theorem compact_apply_of_pointwiseBilinear (hL : CompletedSpaceExtensionExists) {κ : TransitionCocycle 𝒜 W} {κ'' : TransitionCocycle 𝒜 W''} (hκ : κ.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle)
    {σ : InnerProductScale κ.smoothSections} {σ'' : InnerProductScale κ''.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ) (hσ'' : IsEquivalentToCoordinateNorm σ'')
    (β : W →L[ℝ] W →L[ℝ] W'')
    (hβ : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, β (κ a b x v) (κ a b x w) = κ'' a b x (β v w))
    (T : σ.CompletedLevel (7 + 1) →L[ℝ] σ.CompletedLevel (7 + 1) →L[ℝ] σ''.CompletedLevel 7)
    (hT : ExtendsPointwiseBinaryMap σ σ σ'' (7 + 1) (7 + 1) 7 (fun v w => β v w) fun x y => T x y) : ∀ x, IsFiniteRankLimit (T x) :=
  (((hL X 𝒜 W κ σ hκ hσ).2 W κ σ hκ hσ).2.2 W'' κ'' σ'' hκ'' hσ'' β hβ).2 T hT |>.1
end
end MonopoleEquations.LinearizedDeformationComplex
