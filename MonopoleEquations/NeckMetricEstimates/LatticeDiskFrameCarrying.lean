import MonopoleEquations.NeckMetricEstimates.LatticeDiskSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeDiskPotentialFrame

theorem apply_inverse_of_isInvertible {A : RealFourSpace →L[ℝ] RealFourSpace} (h : A.IsInvertible) (w : RealFourSpace) : A (A.inverse w) = w := by
  rcases h with ⟨M, rfl⟩
  simp [ContinuousLinearMap.inverse_equiv]

theorem isInvertible_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩

theorem carriesFrameFunctionAtPoint_congr {e e0 e' : Frame} {f f0 f' : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {s : ℝ} {x : RealFourSpace}
    (he : e x = e0 x) (hf : f x = f0 x) (h : CarriesFrameFunctionAtPoint e0 e' f0 f' φ s x) : CarriesFrameFunctionAtPoint e e' f f' φ s x := by
  unfold CarriesFrameFunctionAtPoint frameChangeDerivative at *
  rw [he, hf]; exact h

theorem carriesFrameFunctionAtPoint_id_trans {e e' e'' : Frame} {f f' f'' : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {s : ℝ} {x : RealFourSpace}
    (h1 : CarriesFrameFunctionAtPoint e e' f f' id 1 x) (hinv : (e' x).IsInvertible) (h2 : CarriesFrameFunctionAtPoint e' e'' f' f'' φ s x) :
    CarriesFrameFunctionAtPoint e e'' f f'' φ s x := by
  have key : frameChangeDerivative e e'' φ x = frameChangeDerivative e' e'' φ x ∘L frameChangeDerivative e e' id x := by
    ext1 v
    simp only [frameChangeDerivative, Frame.coframe, ContinuousLinearMap.comp_apply, fderiv_id, ContinuousLinearMap.id_apply, id_eq,
      apply_inverse_of_isInvertible hinv]
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨?_, ?_, ?_⟩
  · rw [key]; exact orthogonalComplexStructureFacts_holds.isOrientedOrthogonalNormalizingIf_comp b1 a1
  · rw [key, orthogonalComplexStructureFacts_holds.complexStructureSign_comp b1 a1, a2, b2, mul_one]
  · rw [a3, id_eq, b3]

variable [Fact CoframeComplexSecondDerivCalculus]

theorem carriesFrameFunctionAtPoint_potentialFrame_of_holomorphic {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ φ T : RealFourSpace → RealFourSpace} {u uu r : RealFourSpace → ℝ} {x : RealFourSpace}
    (hP : IsCoordinatePrimitive θ Φ x) (hu : IsSmoothNear u x) (hH : coframeComplexSecondDeriv θ u x ∈ posDefComplexLinearOperators)
    (hφ : IsSmoothNear φ x) (huu : IsSmoothNear uu (φ x)) (hT : IsSmoothNear T (Φ x))
    (hJ : ∀ᶠ y in 𝓝 (Φ x), NormalizesComplexStructure (fderiv ℝ T y))
    (hanti : ∀ v, fderiv ℝ T (Φ x) (complexStructure v) = -complexStructure (fderiv ℝ T (Φ x) v))
    (hTi : (fderiv ℝ T (Φ x)).IsInvertible)
    (hφT : ∀ᶠ y in 𝓝 x, φ y = T (Φ y))
    (hr : IsSmoothNear r (Φ x)) (hlr : complexSecondDeriv r (Φ x) = 0) (hur : ∀ᶠ y in 𝓝 x, u y = uu (φ y) + r (Φ y))
    (hdet : Real.log (fderiv ℝ T (Φ x)).det = r (Φ x)) :
    CarriesFrameFunctionAtPoint (frameOfMetric θ (coframeComplexSecondDeriv θ u)) (potentialFrame uu) (halfLogDetSub (coframeComplexSecondDeriv θ u) u) (potentialLogVolume uu) φ (-1) x := by
  have L := (Fact.out : CoframeComplexSecondDerivCalculus)
  have hP' : IsCoordinatePrimitive (fun _ => (1 : RealFourSpace →L[ℝ] RealFourSpace)) id (φ x) :=
    ⟨isSmoothNear_of_contDiff contDiff_id _, Eventually.of_forall fun y => by rw [fderiv_id]; rfl, isInvertible_one⟩
  have hφT' : ∀ᶠ y in 𝓝 x, id (φ y) = T (Φ y) := hφT
  obtain ⟨h1, h2, h3, h4⟩ := L.holomorphic_coord_change hP hP' hφ huu hT hJ hTi hφT' hr hlr hur
  rw [L.coframeComplexSecondDeriv_one uu] at h3 h4
  set A := fderiv ℝ T (Φ x) with hA
  have hH' : complexSecondDeriv uu (φ x) ∈ posDefComplexLinearOperators := by
    obtain ⟨hs, hj⟩ := complexSecondDerivCalculus_holds.complexSecondDeriv_selfAdjoint_complexLinear huu
    refine ⟨⟨hs, fun v hv => ?_⟩, hj⟩
    obtain ⟨M, hM⟩ := hTi
    have hv' : M.symm v ≠ 0 := by simpa using hv
    have e1 : A (M.symm v) = v := by rw [← hM]; simp
    have := h3 (M.symm v) (M.symm v)
    rw [e1] at this
    rw [this]; exact hH.1.2 _ hv'
  have hlink := frameOfMetricCalculus_holds.isOrientedOrthogonal_frameChangeDerivative (θ := θ) (H := coframeComplexSecondDeriv θ u) (θ' := fun _ => 1) (H' := complexSecondDeriv uu) (φ := φ)
    (x := x) A True hP.2.2 isInvertible_one hH.1 hH'.1 h1 h3 h2 (fun _ => ⟨Or.inr hanti, hH, hH'⟩)
  have hsg := (frameChangeSignEqCoframeSign_holds (θ := θ) (H := coframeComplexSecondDeriv θ u) (θ' := fun _ => 1) (H' := complexSecondDeriv uu) (φ := φ)
    (x := x) A hP.2.2 isInvertible_one hH hH' h1 h3).2 hanti
  rw [frameOfMetricCalculus_holds.potentialFrame_eq_frameOfMetric uu]
  refine ⟨hlink, hsg, ?_⟩
  have hpf : potentialLogVolume uu (φ x) = halfLogDetSub (complexSecondDeriv uu) uu (φ x) := L.log_volumeDensity_potentialFrame_sub uu (φ x) hH'.1
  rw [hpf]
  unfold halfLogDetSub
  have hd0 : (complexSecondDeriv uu (φ x)).det ≠ 0 := det_ne_zero_of_mem_posDefOperators hH'.1
  have hA0 : A.det ≠ 0 := ne_of_gt h2
  rw [h4, Real.log_mul hd0 (pow_ne_zero 2 hA0), Real.log_pow, hdet, hur.self_of_nhds]
  push_cast; ring

end MonopoleEquations.LatticeDiskPotentialFrame
