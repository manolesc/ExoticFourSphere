import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
open scoped RealInnerProductSpace ContDiff Topology InnerProduct
open Set Filter ContinuousLinearMap
noncomputable section
namespace MonopoleEquations
namespace MetricFrameConstruction

theorem det_comp (f g : RealFourSpace →L[ℝ] RealFourSpace) : (f ∘L g).det = f.det * g.det :=
  LinearMap.det_comp (f : RealFourSpace →ₗ[ℝ] RealFourSpace) (g : RealFourSpace →ₗ[ℝ] RealFourSpace)

theorem det_inverse {f : RealFourSpace →L[ℝ] RealFourSpace} (hf : f.IsInvertible) : f.inverse.det = f.det⁻¹ := by
  obtain ⟨e, rfl⟩ := hf
  rw [inverse_equiv, ContinuousLinearEquiv.det_coe_symm]

theorem det_adjoint (L : RealFourSpace →L[ℝ] RealFourSpace) : (L†).det = L.det := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  show LinearMap.det ((L†).toLinearMap) = LinearMap.det L.toLinearMap
  rw [← ContinuousLinearMap.adjoint_toLinearMap, ← LinearMap.det_toMatrix b.toBasis,
    LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  simp

theorem isInvertible_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).IsInvertible :=
  ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩

theorem inverse_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).inverse = 1 :=
  inverse_id

variable [hI : Fact InverseSqrtProperties]

theorem isInvertible_inverseSqrt {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefOperators) : (inverseSqrt S).IsInvertible :=
  ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem S hS).1

theorem det_inverseSqrt_pos {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefOperators) : 0 < (inverseSqrt S).det :=
  ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem S hS).2.1

theorem inner_inverse_inverseSqrt_apply {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefOperators) (a b : RealFourSpace) :
    ⟪(inverseSqrt S).inverse a, (inverseSqrt S).inverse b⟫ = ⟪S a, b⟫ := by
  obtain ⟨hinv, -, -, -, hO⟩ := (Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem S hS
  have := hO ((inverseSqrt S).inverse a) ((inverseSqrt S).inverse b)
  rw [hinv.self_apply_inverse, hinv.self_apply_inverse] at this
  exact this.symm

theorem inner_apply_inverseSqrt {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefOperators) (a b : RealFourSpace) :
    ⟪S (inverseSqrt S a), inverseSqrt S b⟫ = ⟪a, b⟫ :=
  ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem S hS).2.2.2.2 a b

theorem sqrt_det_eq_inv_det_inverseSqrt {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefOperators) : √S.det = (inverseSqrt S).det⁻¹ := by
  obtain ⟨-, hp, h2, -, -⟩ := (Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem S hS
  have : S.det = ((inverseSqrt S).det⁻¹) ^ 2 := by
    field_simp
    linarith
  rw [this, Real.sqrt_sq (inv_nonneg.2 hp.le)]

theorem inverseSqrt_apply_complexStructure {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefComplexLinearOperators) (v : RealFourSpace) : inverseSqrt S (complexStructure v) = complexStructure (inverseSqrt S v) :=
  (Fact.out : InverseSqrtProperties).invSqrt_comm_of_comm S hS.1 hS.2 v

theorem inverse_inverseSqrt_apply_complexStructure {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefComplexLinearOperators) (v : RealFourSpace) :
    (inverseSqrt S).inverse (complexStructure v) = complexStructure ((inverseSqrt S).inverse v) := by
  rw [((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem S hS.1).2.2.2.1]
  show inverseSqrt S (S (complexStructure v)) = complexStructure (inverseSqrt S (S v))
  rw [hS.2 v, inverseSqrt_apply_complexStructure hS]

theorem inverse_frameOfMetric {θ H : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace} (hθ : (θ x).IsInvertible) :
    (frameOfMetric θ H x).inverse = (inverseSqrt (H x)).inverse ∘L θ x := by
  unfold frameOfMetric
  rw [IsInvertible.inverse_comp_of_left hθ.inverse, IsInvertible.inverse_inverse hθ]

theorem isInvertible_frameOfMetric_and_coframe_volume {θ H : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace} (hθ : (θ x).IsInvertible) (hH : H x ∈ posDefOperators) :
    (frameOfMetric θ H x).IsInvertible ∧
    (∀ v w, ⟪(frameOfMetric θ H).coframe x v, (frameOfMetric θ H).coframe x w⟫ = ⟪H x (θ x v), θ x w⟫) ∧
    (frameOfMetric θ H).volumeDensity x = √(H x).det * |(θ x).det| := by
  refine ⟨hθ.inverse.comp (isInvertible_inverseSqrt hH), fun v w => ?_, ?_⟩
  · show ⟪(frameOfMetric θ H x).inverse v, (frameOfMetric θ H x).inverse w⟫ = _
    rw [inverse_frameOfMetric hθ]
    exact inner_inverse_inverseSqrt_apply hH _ _
  · unfold Frame.volumeDensity frameOfMetric
    rw [det_comp, det_inverse hθ, sqrt_det_eq_inv_det_inverseSqrt hH, abs_mul, abs_inv, abs_of_pos (det_inverseSqrt_pos hH),
      mul_inv, inv_inv, mul_comm]

theorem contDiffOn_inverse_comp_inverseSqrt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {θ H : F → (RealFourSpace →L[ℝ] RealFourSpace)}
    {s : Set F} (hs : IsOpen s) (hθ : ContDiffOn ℝ ∞ θ s) (hH : ContDiffOn ℝ ∞ H s)
    (h : ∀ z ∈ s, (θ z).IsInvertible ∧ H z ∈ posDefOperators) :
    ContDiffOn ℝ ∞ (fun z => (θ z).inverse ∘L inverseSqrt (H z)) s := by
  intro z hz
  have hzn : s ∈ 𝓝 z := hs.mem_nhds hz
  have h1 : ContDiffAt ℝ ∞ (fun z => (θ z).inverse) z :=
    (h z hz).1.contDiffAt_map_inverse.comp z (hθ.contDiffAt hzn)
  have h2 : ContDiffAt ℝ ∞ (fun z => inverseSqrt (H z)) z := by
    have hP : H z ∈ positiveDefiniteOperators := (h z hz).2.2
    exact ((Fact.out : InverseSqrtProperties).invSqrt_spec.1.contDiffAt ((Fact.out : InverseSqrtProperties).isOpen_posSymmPart.mem_nhds hP)).comp z
      (hH.contDiffAt hzn)
  exact (h1.clm_comp h2).contDiffWithinAt

theorem frameChangeDerivative_frameOfMetric {θ H θ' H' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (A : RealFourSpace →L[ℝ] RealFourSpace) (nj : Prop)
    (hθ : (θ x).IsInvertible) (hθ' : (θ' (φ x)).IsInvertible) (hH : H x ∈ posDefOperators)
    (hH' : H' (φ x) ∈ posDefOperators) (hc : θ' (φ x) ∘L fderiv ℝ φ x = A ∘L θ x)
    (hA : ∀ v w, ⟪H' (φ x) (A v), A w⟫ = ⟪H x v, w⟫) (hdet : 0 < A.det)
    (hnj : nj → NormalizesComplexStructure A ∧ H x ∈ posDefComplexLinearOperators ∧ H' (φ x) ∈ posDefComplexLinearOperators) :
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (frameOfMetric θ H) (frameOfMetric θ' H') φ x) nj := by
  have hC : frameChangeDerivative (frameOfMetric θ H) (frameOfMetric θ' H') φ x =
      (inverseSqrt (H' (φ x))).inverse ∘L A ∘L inverseSqrt (H x) := by
    unfold frameChangeDerivative Frame.coframe
    rw [inverse_frameOfMetric hθ']
    ext1 v
    have h1 := DFunLike.congr_fun hc ((θ x).inverse (inverseSqrt (H x) v))
    simp only [comp_apply] at h1
    simp only [frameOfMetric, comp_apply, h1, hθ.self_apply_inverse]
  rw [hC]
  refine ⟨fun v => ?_, ?_, fun hn => ?_⟩
  · have h : ‖((inverseSqrt (H' (φ x))).inverse ∘L A ∘L inverseSqrt (H x)) v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [comp_apply]
      rw [inner_inverse_inverseSqrt_apply hH', hA, inner_apply_inverseSqrt hH]
    rw [← Real.sqrt_sq (norm_nonneg (((inverseSqrt (H' (φ x))).inverse ∘L A ∘L inverseSqrt (H x)) v)), h,
      Real.sqrt_sq (norm_nonneg v)]
  · rw [det_comp, det_comp, det_inverse (isInvertible_inverseSqrt hH')]
    exact mul_pos (inv_pos.2 (det_inverseSqrt_pos hH')) (mul_pos hdet (det_inverseSqrt_pos hH))
  · obtain ⟨hJA, hHx, hH'x⟩ := hnj hn
    rcases hJA with hJ | hJ
    · left
      intro v
      simp only [comp_apply, inverseSqrt_apply_complexStructure hHx, hJ, inverse_inverseSqrt_apply_complexStructure hH'x]
    · right
      intro v
      simp only [comp_apply, inverseSqrt_apply_complexStructure hHx, hJ, map_neg, inverse_inverseSqrt_apply_complexStructure hH'x]

theorem potentialFrame_eq_frameOfMetric (u : RealFourSpace → ℝ) : potentialFrame u = frameOfMetric (fun _ => 1) (complexSecondDeriv u) := by
  funext x
  unfold potentialFrame frameOfMetric
  rw [inverse_one]
  rfl

theorem pullbackFrame_frameOfMetric (θ H : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (φ : RealFourSpace → RealFourSpace) (x : RealFourSpace) (_hφ : (fderiv ℝ φ x).IsInvertible)
    (hθ : (θ (φ x)).IsInvertible) :
    pullbackFrame (frameOfMetric θ H) φ x = frameOfMetric (fun y => θ (φ y) ∘L fderiv ℝ φ y) (H ∘ φ) x := by
  unfold pullbackFrame frameOfMetric
  rw [IsInvertible.inverse_comp_of_left hθ]
  rfl

theorem convexComb_mem_posDefComplexLinearOperators : ∀ H ∈ posDefComplexLinearOperators, ∀ H' ∈ posDefComplexLinearOperators, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • H + t • H' ∈ posDefComplexLinearOperators := by
  intro H hH H' hH' t ht
  refine ⟨⟨fun v w => ?_, fun v hv => ?_⟩, fun v => ?_⟩
  · simp only [add_apply, smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hH.1.1 v w, hH'.1.1 v w]
  · simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    have a := hH.1.2 v hv
    have b := hH'.1.2 v hv
    obtain ⟨h0, h1⟩ := ht
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      norm_num
      exact a
    · nlinarith [mul_pos h b, mul_nonneg (sub_nonneg.2 h1) a.le]
  · show (1 - t) • H (complexStructure v) + t • H' (complexStructure v) = complexStructure ((1 - t) • H v + t • H' v)
    rw [hH.2 v, hH'.2 v]
    simp only [complexStructure, map_add, map_smul]

theorem frameChangeDerivative_potentialFrame_and_volumeDensity [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] {u u' r : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hφ : IsSmoothNear φ x)
    (hu' : IsSmoothNear u' (φ x)) (hr : IsSmoothNear r x) (hr0 : complexSecondDeriv r x = 0)
    (hJ : ∀ᶠ y in 𝓝 x, NormalizesComplexStructure (fderiv ℝ φ y)) (hu : u =ᶠ[𝓝 x] fun y => u' (φ y) + r y)
    (hS : complexSecondDeriv u x ∈ posDefOperators) (hS' : complexSecondDeriv u' (φ x) ∈ posDefOperators) :
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (potentialFrame u) (potentialFrame u') φ x) True ∧ (potentialFrame u).volumeDensity x = (potentialFrame u').volumeDensity (φ x) * (fderiv ℝ φ x).det := by
  have hL : ComplexSecondDerivCalculus := Fact.out
  have hsmc : IsSmoothNear (fun y => u' (φ y)) x := by
    have hcont : ContinuousAt φ x := hφ.self_of_nhds.continuousAt
    have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u' (φ y) := hcont.eventually hu'
    filter_upwards [hφ, h2] with y h1 h2 using h2.comp y h1
  have hlev : complexSecondDeriv u x = complexSecondDeriv (fun y => u' (φ y)) x := by
    rw [(hL.complexSecondDeriv_congr_eventuallyEq hu).self_of_nhds, (hL.complexSecondDeriv_add_sub hsmc hr).1, hr0, add_zero]
  set L := fderiv ℝ φ x with hLdef
  have hinner : ∀ v w, ⟪complexSecondDeriv u x v, w⟫ = ⟪complexSecondDeriv u' (φ x) (L v), L w⟫ := fun v w => by
    rw [hlev]
    exact hL.inner_complexSecondDeriv_comp_of_normalizes hφ hu' hJ v w
  have hinj : Function.Injective L := by
    intro a b hab
    by_contra hne
    have h := hS.2 (a - b) (sub_ne_zero.2 hne)
    rw [hinner, map_sub, hab, sub_self, map_zero, inner_zero_left] at h
    exact lt_irrefl _ h
  have hLinv : L.IsInvertible := by
    let e := LinearEquiv.ofBijective (L : RealFourSpace →ₗ[ℝ] RealFourSpace)
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    exact ⟨e.toContinuousLinearEquiv, rfl⟩
  have hNJ : NormalizesComplexStructure L := hJ.self_of_nhds
  have hdet : 0 < L.det := (Fact.out : OrthogonalComplexStructureFacts).det_pos_of_normalizesComplexStructure hLinv hNJ
  have hH1 : complexSecondDeriv u x ∈ posDefComplexLinearOperators := ⟨hS, by rw [hlev]; exact (hL.complexSecondDeriv_selfAdjoint_complexLinear hsmc).2⟩
  have hH2 : complexSecondDeriv u' (φ x) ∈ posDefComplexLinearOperators := ⟨hS', (hL.complexSecondDeriv_selfAdjoint_complexLinear hu').2⟩
  refine ⟨?_, ?_⟩
  · rw [potentialFrame_eq_frameOfMetric u, potentialFrame_eq_frameOfMetric u']
    refine frameChangeDerivative_frameOfMetric (θ := fun _ => 1) (θ' := fun _ => 1) L True isInvertible_one isInvertible_one hS hS'
      ?_ (fun v w => (hinner v w).symm) hdet (fun _ => ⟨hNJ, hH1, hH2⟩)
    ext1 v
    rfl
  · have hSeq : complexSecondDeriv u x = L† ∘L complexSecondDeriv u' (φ x) ∘L L := by
      ext1 v
      apply ext_inner_right ℝ
      intro w
      rw [hinner]
      simp only [comp_apply, adjoint_inner_left]
    rw [potentialFrame_eq_frameOfMetric u, potentialFrame_eq_frameOfMetric u', (isInvertible_frameOfMetric_and_coframe_volume (θ := fun _ => 1) isInvertible_one hS).2.2,
      (isInvertible_frameOfMetric_and_coframe_volume (θ := fun _ => 1) isInvertible_one hS').2.2, hSeq, det_comp, det_comp, det_adjoint]
    have h1 : (1 : RealFourSpace →L[ℝ] RealFourSpace).det = 1 := LinearMap.det_id
    rw [h1, abs_one, mul_one, mul_one, show L.det * ((complexSecondDeriv u' (φ x)).det * L.det) =
      L.det ^ 2 * (complexSecondDeriv u' (φ x)).det by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdet.le, mul_comm]

end MetricFrameConstruction

open MetricFrameConstruction in
theorem frameOfMetricCalculus_of_metricConnection [Fact OrthogonalComplexStructureFacts] [Fact InverseSqrtProperties] [Fact ComplexSecondDerivCalculus] : FrameOfMetricCalculus where
  isInvertible_frameOfMetric := fun hθ hH => isInvertible_frameOfMetric_and_coframe_volume hθ hH
  frameOfMetric_isSmoothOn := fun hU hθ hH h =>
    ⟨hU, contDiffOn_inverse_comp_inverseSqrt hU hθ hH h, fun x hx => (isInvertible_frameOfMetric_and_coframe_volume (h x hx).1 (h x hx).2).1⟩
  contDiffOn_parametric := fun {θ H _} hU hθ hH h =>
    contDiffOn_inverse_comp_inverseSqrt (θ := fun z : ℝ × RealFourSpace => θ z.1 z.2) (H := fun z : ℝ × RealFourSpace => H z.1 z.2)
      (isOpen_univ.prod hU) hθ hH (fun z hz => h z.1 z.2 hz.2)
  potentialFrame_eq_frameOfMetric := potentialFrame_eq_frameOfMetric
  pullbackFrame_frameOfMetric := pullbackFrame_frameOfMetric
  isOrientedOrthogonal_frameChangeDerivative := fun A nj hθ hθ' hH hH' hc hA hdet hnj => frameChangeDerivative_frameOfMetric A nj hθ hθ' hH hH' hc hA hdet hnj
  frameChange_potentialFrame_of_pluriharmonic := fun hφ hu' hr hr0 hJ hu hS hS' => frameChangeDerivative_potentialFrame_and_volumeDensity hφ hu' hr hr0 hJ hu hS hS'
  frameOfMetric_convex_comb := convexComb_mem_posDefComplexLinearOperators

instance instFactFrameOfMetricCalculus [Fact OrthogonalComplexStructureFacts] [Fact InverseSqrtProperties] [Fact ComplexSecondDerivCalculus] :
    Fact FrameOfMetricCalculus := ⟨frameOfMetricCalculus_of_metricConnection⟩

end MonopoleEquations
