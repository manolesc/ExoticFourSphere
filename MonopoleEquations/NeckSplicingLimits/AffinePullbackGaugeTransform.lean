import MonopoleEquations.NeckSplicingLimits.AffineRescaleConvergence
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescaleConvergence
variable {r s : ℕ}

theorem sum_smul_single_eq (v : RealFourSpace) : ∑ j, v j • (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) = v := by
  simpa using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
theorem sum_smul_apply_single {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (T : RealFourSpace →L[ℝ] W) (v : RealFourSpace) :
    ∑ j, v j • T (EuclideanSpace.single j 1) = T v := by
  conv_rhs => rw [← sum_smul_single_eq v]
  simp only [map_sum, map_smul]

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem cotangentTensorMap_id_apply (D : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) (m : Fin 4) :
    pullbackTensorMap D (ContinuousLinearMap.id ℝ W) a m = ∑ j, D (EuclideanSpace.single m 1) j • a j := by
  simp [pullbackTensorMap, piLpProj, piLpCLM]
theorem cotangentTensorMap_id_comp (D D' : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor W) :
    pullbackTensorMap D (ContinuousLinearMap.id ℝ W) (pullbackTensorMap D' (ContinuousLinearMap.id ℝ W) a) =
      pullbackTensorMap (D' ∘L D) (ContinuousLinearMap.id ℝ W) a := by
  refine PiLp.ext fun m => ?_
  simp only [cotangentTensorMap_id_apply, Finset.smul_sum, smul_smul, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← sum_smul_apply_single D' (D (EuclideanSpace.single m 1))]
  simp
theorem cotangentTensorMap_id_id (a : CotangentTensor W) :
    pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ W) a = a := by
  refine PiLp.ext fun m => ?_
  simp [cotangentTensorMap_id_apply]
def cotangentTensorMapCLM (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] CotangentTensor W →L[ℝ] CotangentTensor W := LinearMap.toContinuousLinearMap
  { toFun := fun D => pullbackTensorMap D (ContinuousLinearMap.id ℝ W)
    map_add' := fun D D' => by
      ext1 a
      refine PiLp.ext fun m => ?_
      simp [cotangentTensorMap_id_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c D => by
      ext1 a
      refine PiLp.ext fun m => ?_
      simp [cotangentTensorMap_id_apply, Finset.smul_sum, smul_smul] }
end

theorem flat_isSmoothOn {V : Set RealFourSpace} (hV : IsOpen V) : Frame.flat.IsSmoothOn V :=
  ⟨hV, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
theorem gaugeTransform_congr_apply (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {y : RealFourSpace} (h : A y = A' y) :
    gaugeTransform e g A y = gaugeTransform e g A' y := by
  simp only [gaugeTransform, h]

theorem pullbackPotential_gaugeTransform (e e' : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace)
    (O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (x : RealFourSpace) (hψ : DifferentiableAt ℝ ψ x) (hg : DifferentiableAt ℝ g (ψ x))
    (h : fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O x) :
    pullbackPotential (gaugeTransform e' g A) ψ O x = gaugeTransform e (g ∘ ψ) (pullbackPotential A ψ O) x := by
  refine PiLp.ext fun i => ?_
  have hf : e.directionalDeriv i (g ∘ ψ) x = ∑ j, O x (EuclideanSpace.single i 1) j • e'.directionalDeriv j g (ψ x) := by
    have := sum_smul_apply_single (fderiv ℝ g (ψ x) ∘L e' (ψ x)) (O x (EuclideanSpace.single i 1))
    have h2 := congrArg (fun T => T (EuclideanSpace.single i 1)) h
    simp only [ContinuousLinearMap.comp_apply] at this h2
    simp only [Frame.directionalDeriv, Frame.basisVector, fderiv_comp x hg hψ, ContinuousLinearMap.comp_apply, this, h2]
  simp only [pullbackPotential, cotangentTensorMap_id_apply, gaugeTransform, hf]
  simp [smul_sub, Finset.sum_sub_distrib, map_sum, map_smul, Finset.sum_mul]

theorem differentiableAt_of_contDiffOn_of_isOpen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F} {U : Set RealFourSpace} {x : RealFourSpace}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem fderiv_comp_eq_id_of_leftInvOn {ψ χ : RealFourSpace → RealFourSpace} {O O₂ : Set RealFourSpace} (hO : IsOpen O) (hO₂ : IsOpen O₂) (hψ : ContDiffOn ℝ ∞ ψ O)
    (hχ : ContDiffOn ℝ ∞ χ O₂) (hm : MapsTo χ O₂ O) (h : ∀ x ∈ O₂, ψ (χ x) = x) {x : RealFourSpace} (hx : x ∈ O₂) :
    fderiv ℝ ψ (χ x) ∘L fderiv ℝ χ x = ContinuousLinearMap.id ℝ RealFourSpace := by
  rw [← fderiv_comp x (differentiableAt_of_contDiffOn_of_isOpen hψ hO (hm hx)) (differentiableAt_of_contDiffOn_of_isOpen hχ hO₂ hx)]
  have : ψ ∘ χ =ᶠ[𝓝 x] id := by filter_upwards [hO₂.mem_nhds hx] with y hy using h y hy
  rw [this.fderiv_eq, fderiv_id]

theorem contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U :=
  ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A (flat_isSmoothOn he.isOpen) he contDiffOn_id
    (mapsTo_id _) (fun x hx => by
      ext1 v; simp [Frame.flat, Frame.coframe, (he.isInvertible x hx).self_apply_inverse]) hA).1

theorem components_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 ∧
    k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) ∧ star k.2.1 * k.2.1 = 1 := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 hk
  have a1 : star k.1 * k.1 = 1 := congrArg (·.1) h1
  have a2 : star k.2.1 * k.2.1 = 1 := congrArg (·.2.1) h1
  have key : ∀ p : ℍ, star p * p = 1 → ‖p‖ = 1 := fun p hp => by
    have := congrArg norm hp
    rw [norm_mul, norm_star, norm_one] at this
    nlinarith [norm_nonneg p]
  exact ⟨key _ a1, key _ a2, Unitary.mem_iff.2 ⟨congrArg (·.2.2) h1, congrArg (·.2.2) h2⟩, a2⟩

section
variable {e e₂ : Frame} {O O₂ : Set RealFourSpace} {ψ χ : RealFourSpace → RealFourSpace} {κ : RealFourSpace → SpinGaugeMonoid r s} {A A₂ : GaugePotential r s}

theorem isSmoothUnitaryOn_gaugePart (hT : IsTransition e O e₂ O₂ ψ κ) : IsSmoothUnitaryOn (SpinGaugeMonoid.gaugePart κ) O :=
  ⟨hT.contDiffOn.snd.snd, fun x hx => (components_of_mem_unitary (hT.mem_unitary x hx)).2.2.1⟩

theorem isSmoothUnitaryOn_comp {g : RealFourSpace → GaugeAmbientAlgebra r s} {V V' : Set RealFourSpace} (hg : IsSmoothUnitaryOn g V') (hχ : ContDiffOn ℝ ∞ χ V)
    (hm : MapsTo χ V V') : IsSmoothUnitaryOn (fun x => g (χ x)) V :=
  ⟨hg.contDiffOn.comp hχ hm, fun _ hx => hg.mem_unitary _ (hm hx)⟩

theorem contDiffOn_of_eq_transitionPotential [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] (hT : IsTransition e O e₂ O₂ ψ κ) (hA₂ : ContDiffOn ℝ ∞ A₂ O₂)
    (hA : ∀ x ∈ O, A x = transitionPotential e ψ κ A₂ x) : ContDiffOn ℝ ∞ A O := by
  have h1 := ((Fact.out : FieldStrengthPullbackNaturality) r s e e₂ O O₂ ψ (SpinGaugeMonoid.frameChange κ) A₂ hT.isLocalIsometry.source_smoothOn hT.isLocalIsometry.target_smoothOn hT.isLocalIsometry.contDiffOn
    hT.isLocalIsometry.mapsTo hT.isLocalIsometry.fderiv_comp_frame_eq hA₂).1
  exact ((Fact.out : CurvatureGaugeCovariant) r s e O _ _ hT.isLocalIsometry.source_smoothOn h1 (isSmoothUnitaryOn_gaugePart hT)).1.congr hA

theorem pullbackPotential_coordinatePotential_apply (hT : IsTransition e O e₂ O₂ ψ κ) (hA : ∀ x ∈ O, A x = transitionPotential e ψ κ A₂ x)
    (hχ : ContDiffOn ℝ ∞ χ O₂) (hm : MapsTo χ O₂ O) (h : ∀ x ∈ O₂, ψ (χ x) = x) {x : RealFourSpace} (hx : x ∈ O₂) :
    pullbackPotential (coordinatePotential e A) χ (fderiv ℝ χ) x = gaugeTransform Frame.flat (SpinGaugeMonoid.gaugePart κ ∘ χ) (coordinatePotential e₂ A₂) x := by
  have hO := hT.isLocalIsometry.source_smoothOn.isOpen
  have hO₂ := hT.isLocalIsometry.target_smoothOn.isOpen
  have hi := hT.isLocalIsometry.source_smoothOn.isInvertible _ (hm hx)
  have hi₂ := hT.isLocalIsometry.target_smoothOn.isInvertible _ hx
  have h1 : pullbackPotential (coordinatePotential e A) χ (fderiv ℝ χ) x =
      pullbackPotential (transitionPotential e ψ κ A₂) χ (fun y => e.coframe (χ y) ∘L fderiv ℝ χ y) x := by
    simp only [pullbackPotential, coordinatePotential, cotangentTensorMap_id_comp, id, hA _ (hm hx)]
  rw [h1, transitionPotential, pullbackPotential_gaugeTransform Frame.flat e _ _ χ _ x (differentiableAt_of_contDiffOn_of_isOpen hχ hO₂ hx) (differentiableAt_of_contDiffOn_of_isOpen (isSmoothUnitaryOn_gaugePart hT).contDiffOn hO (hm hx))
    (by ext1 v; simp [Frame.flat, Frame.coframe, hi.self_apply_inverse])]
  apply gaugeTransform_congr_apply
  simp only [pullbackPotential, coordinatePotential, cotangentTensorMap_id_comp, id, h x hx]
  congr 2
  ext1 v
  have e1 := congrArg (fun T => T (e.coframe (χ x) (fderiv ℝ χ x v))) (hT.isLocalIsometry.fderiv_comp_frame_eq _ (hm hx))
  have e2 := congrArg (fun T => T v) (fderiv_comp_eq_id_of_leftInvOn hO hO₂ hT.isLocalIsometry.contDiffOn hχ hm h hx)
  simp only [ContinuousLinearMap.comp_apply, Frame.coframe, hi.self_apply_inverse, h x hx,
    ContinuousLinearMap.id_apply] at e1 e2 ⊢
  rw [eq_comm, hi₂.inverse_apply_eq, ← e1, e2]

theorem coordinatePotential_eqOn_gaugeTransform_pullback [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] (hT : IsTransition e O e₂ O₂ ψ κ) (hA₂ : ContDiffOn ℝ ∞ A₂ O₂)
    (hA : ∀ x ∈ O, A x = transitionPotential e ψ κ A₂ x)
    (hχ : ContDiffOn ℝ ∞ χ O₂) (hm : MapsTo χ O₂ O) (h : ∀ x ∈ O₂, ψ (χ x) = x) :
    EqOn (coordinatePotential e₂ A₂) (gaugeTransform Frame.flat (fun x => star (SpinGaugeMonoid.gaugePart κ (χ x)))
      (pullbackPotential (coordinatePotential e A) χ (fderiv ℝ χ))) O₂ := by
  intro x hx
  rw [gaugeTransform_congr_apply _ _ (pullbackPotential_coordinatePotential_apply hT hA hχ hm h hx)]
  exact (((Fact.out : CurvatureGaugeCovariant) r s Frame.flat O₂ _ _ (flat_isSmoothOn hT.isLocalIsometry.target_smoothOn.isOpen)
    (contDiffOn_coordinatePotential hT.isLocalIsometry.target_smoothOn hA₂) (isSmoothUnitaryOn_comp (isSmoothUnitaryOn_gaugePart hT) hχ hm)).2.2.2.2.1 hx).symm
end

theorem isSmoothUnitaryOn_and_affinePullback_eqOn_pullback [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant] {B B₂ : GaugePotential r s} {h g : RealFourSpace → GaugeAmbientAlgebra r s} {χ τ : RealFourSpace → RealFourSpace}
    {O₂ V V' : Set RealFourSpace} {z z₂ : RealFourSpace} {lam : ℝ} {L L₂ : RealFourSpace →L[ℝ] RealFourSpace} (hO₂ : IsOpen O₂) (hV : IsOpen V)
    (hV' : IsOpen V') (hχ : ContDiffOn ℝ ∞ χ O₂) (hB₂ : ContDiffOn ℝ ∞ B₂ O₂) (hh : IsSmoothUnitaryOn h O₂)
    (hI : ∀ x ∈ O₂, pullbackPotential B χ (fderiv ℝ χ) x = gaugeTransform Frame.flat h B₂ x)
    (hτ : ContDiffOn ℝ ∞ τ V) (hm : MapsTo τ V V') (hg : IsSmoothUnitaryOn g V')
    (hm₂ : MapsTo (affineRescale z₂ lam L₂) V O₂) (he : ∀ y, affineRescale z lam L (τ y) = χ (affineRescale z₂ lam L₂ y)) :
    IsSmoothUnitaryOn (fun y => g (τ y) * h (affineRescale z₂ lam L₂ y)) V ∧
    EqOn (gaugeTransform Frame.flat (fun y => g (τ y) * h (affineRescale z₂ lam L₂ y)) (affinePullback B₂ z₂ lam L₂))
      (pullbackPotential (gaugeTransform Frame.flat g (affinePullback B z lam L)) τ (fderiv ℝ τ)) V := by
  have u1 := isSmoothUnitaryOn_comp hg hτ hm
  have u2 := isSmoothUnitaryOn_comp hh (contDiff_affineRescale z₂ lam L₂).contDiffOn hm₂
  refine ⟨⟨u1.contDiffOn.mul u2.contDiffOn, fun y hy => Submonoid.mul_mem _ (u1.mem_unitary y hy) (u2.mem_unitary y hy)⟩,
    fun y hy => ?_⟩
  have hs : ContDiffOn ℝ ∞ (affinePullback B₂ z₂ lam L₂) V :=
    (pullbackTensorMap (lam • L₂) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))).contDiff.comp_contDiffOn
      (hB₂.comp (contDiff_affineRescale z₂ lam L₂).contDiffOn hm₂)
  rw [← ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat V _ _ (flat_isSmoothOn hV) hs u2).2.2.2.1 _ u1 hy,
    pullbackPotential_gaugeTransform Frame.flat Frame.flat _ _ τ _ y (differentiableAt_of_contDiffOn_of_isOpen hτ hV hy) (differentiableAt_of_contDiffOn_of_isOpen hg.contDiffOn hV' (hm hy))
      (by ext1 v; simp [Frame.flat])]
  apply gaugeTransform_congr_apply
  have h1 := pullbackPotential_gaugeTransform Frame.flat Frame.flat h B₂ (affineRescale z₂ lam L₂) (fun _ => lam • L₂) y
    (hasFDerivAt_affineRescale _ _ _ _).differentiableAt (differentiableAt_of_contDiffOn_of_isOpen hh.contDiffOn hO₂ (hm₂ hy))
    (by rw [(hasFDerivAt_affineRescale _ _ _ _).fderiv]; ext1 v; simp [Frame.flat])
  refine h1.symm.trans ?_
  have h2 : (lam • L) ∘L fderiv ℝ τ y = fderiv ℝ χ (affineRescale z₂ lam L₂ y) ∘L (lam • L₂) := by
    have a1 := (hasFDerivAt_affineRescale z lam L (τ y)).comp y (differentiableAt_of_contDiffOn_of_isOpen hτ hV hy).hasFDerivAt
    have a2 := (differentiableAt_of_contDiffOn_of_isOpen hχ hO₂ (hm₂ hy)).hasFDerivAt.comp y (hasFDerivAt_affineRescale z₂ lam L₂ y)
    have : affineRescale z lam L ∘ τ = χ ∘ affineRescale z₂ lam L₂ := funext he
    rw [this] at a1
    exact a1.unique a2
  have h3 := hI _ (hm₂ hy)
  simp only [pullbackPotential] at h3
  simp only [pullbackPotential, affinePullback, ← h3, cotangentTensorMap_id_comp, h2, he]

end AffineRescaleConvergence
end MonopoleEquations
