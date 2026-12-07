import MonopoleEquations.APrioriEstimates.FirstOrderBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.LocalSupremumBound
open MonopoleEquations

def BoundedSecondOrderDataAt (K : ℝ) (d : Frame × (RealFourSpace → ℝ) × (RealFourSpace → ℝ)) (x : RealFourSpace) : Prop :=
  ∃ U : Set RealFourSpace, d.1.IsSmoothOn U ∧ FrameBoundedOn d.1 U 2 K ∧ IteratedFDerivBoundedOn d.2.1 U 2 K ∧ IteratedFDerivBoundedOn d.2.2 U 2 K ∧
    ContDiffOn ℝ ∞ d.2.1 U ∧ ContDiffOn ℝ ∞ d.2.2 U ∧ x ∈ U

variable {K : ℝ}

theorem norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (y : RealFourSpace) :
    ‖iteratedFDeriv ℝ 2 f y‖ = ‖fderiv ℝ (fderiv ℝ f) y‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem firstOrderBoundAt_of_contDiffOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {U : Set RealFourSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) {C : ℝ}
    (h0 : ‖iteratedFDeriv ℝ 0 f x‖ ≤ C) (h1 : ‖iteratedFDeriv ℝ 1 f x‖ ≤ C) : FirstOrderBoundAt f x C := by
  have hc : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  exact ⟨hc.differentiableAt (by simp), by simpa using h0, by simpa using h1⟩

theorem firstOrderBoundAt_fderiv_of_contDiffOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {U : Set RealFourSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) {C : ℝ}
    (h1 : ‖iteratedFDeriv ℝ 1 f x‖ ≤ C) (h2 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) : FirstOrderBoundAt (fderiv ℝ f) x C := by
  have hc : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hc.fderiv_right (m := ∞) (by simp)
  exact ⟨hd.differentiableAt (by simp), by simpa using h1, by rw [← norm_iteratedFDeriv_two_eq_norm_fderiv_fderiv]; exact h2⟩

theorem uniformFirstOrderBound_frame : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => d.1 :=
  ⟨K, fun _ _ ⟨_, he, hB, _, _, _, _, hx⟩ => firstOrderBoundAt_of_contDiffOn he.isOpen he.contDiffOn hx
    ((hB _ hx).2 0 (by norm_num)) ((hB _ hx).2 1 (by norm_num))⟩

theorem uniformFirstOrderBound_fderiv_frame : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => fderiv ℝ d.1 :=
  ⟨K, fun _ _ ⟨_, he, hB, _, _, _, _, hx⟩ => firstOrderBoundAt_fderiv_of_contDiffOn he.isOpen he.contDiffOn hx
    ((hB _ hx).2 1 (by norm_num)) ((hB _ hx).2 2 le_rfl)⟩

theorem uniformFirstOrderBound_fderiv_potential : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => fderiv ℝ d.2.1 :=
  ⟨K, fun _ _ ⟨_, he, _, hf, _, hsf, _, hx⟩ => firstOrderBoundAt_fderiv_of_contDiffOn he.isOpen hsf hx
    (hf _ hx 1 (by norm_num)) (hf _ hx 2 le_rfl)⟩

theorem uniformFirstOrderBound_weight : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => d.2.2 :=
  ⟨K, fun _ _ ⟨_, he, _, _, hρ, _, hsρ, hx⟩ => firstOrderBoundAt_of_contDiffOn he.isOpen hsρ hx
    (hρ _ hx 0 (by norm_num)) (hρ _ hx 1 (by norm_num))⟩

theorem uniformFirstOrderBound_basisVector (i : Fin 4) : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => d.1.basisVector i :=
  (uniformFirstOrderBound_frame.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1))).congr_of_eq rfl

theorem uniformFirstOrderBound_fderiv_basisVector (i : Fin 4) : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => fderiv ℝ (d.1.basisVector i) := by
  refine (uniformFirstOrderBound_fderiv_frame.continuousLinearMap_comp (ContinuousLinearMap.compL ℝ RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) RealFourSpace
    (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)))).congr_of_forall_eventuallyEq ?_
  rintro d x ⟨U, he, -, -, -, -, -, hx⟩
  filter_upwards [he.isOpen.mem_nhds hx] with y hy
  have hd : DifferentiableAt ℝ d.1 y :=
    (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have h := ((ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp y
    hd.hasFDerivAt).fderiv
  exact h.symm

theorem uniformFirstOrderBound_bracket_basisVector (i j : Fin 4) :
    UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => VectorField.lieBracket ℝ (d.1.basisVector i) (d.1.basisVector j) :=
  (((uniformFirstOrderBound_fderiv_basisVector j).continuousLinearMap_apply (uniformFirstOrderBound_basisVector i)).sub ((uniformFirstOrderBound_fderiv_basisVector i).continuousLinearMap_apply (uniformFirstOrderBound_basisVector j))).congr_of_eq rfl

theorem uniformFirstOrderBound_coframe : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => d.1.coframe := by
  refine ⟨max K 1 ^ 3, fun d x ⟨U, he, hB, _, _, _, _, hx⟩ => ?_⟩
  have k1 : 1 ≤ max K 1 := le_max_right _ _
  have hk : 0 ≤ max K 1 := zero_le_one.trans k1
  obtain ⟨M, hM⟩ := he.isInvertible x hx
  have hcx : d.1.coframe x = (M.symm : RealFourSpace →L[ℝ] RealFourSpace) := by
    rw [Frame.coframe, ← hM, ContinuousLinearMap.inverse_equiv]
  have hco0 : ‖d.1.coframe x‖ ≤ max K 1 := (hB x hx).1.trans (le_max_left _ _)
  have hde : ‖fderiv ℝ d.1 x‖ ≤ max K 1 := by
    have := (hB x hx).2 1 (by norm_num); rw [norm_iteratedFDeriv_one] at this
    exact this.trans (le_max_left _ _)
  have hdiff : DifferentiableAt ℝ d.1 x :=
    (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt (by simp)
  let u : (RealFourSpace →L[ℝ] RealFourSpace)ˣ := ⟨(M : RealFourSpace →L[ℝ] RealFourSpace), (M.symm : RealFourSpace →L[ℝ] RealFourSpace), by ext; simp, by ext; simp⟩
  have hu : (u : RealFourSpace →L[ℝ] RealFourSpace) = d.1 x := hM
  have huinv : ((u⁻¹ : (RealFourSpace →L[ℝ] RealFourSpace)ˣ) : RealFourSpace →L[ℝ] RealFourSpace) = d.1.coframe x := by rw [hcx]; rfl
  have hR := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hR
  have hco : d.1.coframe = Ring.inverse ∘ d.1 := by
    funext y; rw [Function.comp_apply, ContinuousLinearMap.ringInverse_eq_inverse]; rfl
  have hD := hR.comp x hdiff.hasFDerivAt
  rw [← hco] at hD
  show FirstOrderBoundAt d.1.coframe x _
  refine ⟨hD.differentiableAt, hco0.trans (le_self_pow₀ k1 (by norm_num)), ?_⟩
  rw [hD.fderiv, huinv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_neg]
  have h1 := ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ (RealFourSpace →L[ℝ] RealFourSpace) (d.1.coframe x) (d.1.coframe x)
  calc ‖ContinuousLinearMap.mulLeftRight ℝ (RealFourSpace →L[ℝ] RealFourSpace) (d.1.coframe x) (d.1.coframe x)‖ * ‖fderiv ℝ d.1 x‖
      ≤ (‖d.1.coframe x‖ * ‖d.1.coframe x‖) * ‖fderiv ℝ d.1 x‖ := by gcongr
    _ ≤ (max K 1 * max K 1) * max K 1 := by gcongr
    _ = max K 1 ^ 3 := by ring

theorem uniformFirstOrderBound_structureCoeff (i j m : Fin 4) : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => d.1.structureCoeff i j m :=
  ((uniformFirstOrderBound_coframe.continuousLinearMap_apply (uniformFirstOrderBound_bracket_basisVector i j)).apply m).congr_of_eq rfl

theorem uniformFirstOrderBound_connectionCoeff (i j m : Fin 4) : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d => d.1.connectionCoeff i j m :=
  ((((uniformFirstOrderBound_structureCoeff i j m).sub (uniformFirstOrderBound_structureCoeff i m j)).sub (uniformFirstOrderBound_structureCoeff j m i)).const_smul (1 / 2)).congr_of_eq (by
    funext d y; simp only [Frame.connectionCoeff, smul_eq_mul]; ring)

theorem uniformFirstOrderBound_selfDualConnectionForm (i : Fin 4) : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d y => d.1.selfDualConnectionForm y i :=
  (UniformFirstOrderBound.sum Finset.univ fun j _ => UniformFirstOrderBound.sum Finset.univ fun k _ =>
    ((uniformFirstOrderBound_connectionCoeff i j k).const_smul (1 / 4)).smul (UniformFirstOrderBound.const (quaternionBasis k * star (quaternionBasis j)))).congr_of_eq (by
    funext d y; simp only [Frame.selfDualConnectionForm, smul_eq_mul]; congr 1; funext j; congr 1; funext k; congr 1; ring)

theorem uniformFirstOrderBound_antiSelfDualConnectionForm (i : Fin 4) : UniformFirstOrderBound (BoundedSecondOrderDataAt K) fun d y => d.1.antiSelfDualConnectionForm y i :=
  (UniformFirstOrderBound.sum Finset.univ fun j _ => UniformFirstOrderBound.sum Finset.univ fun k _ =>
    ((uniformFirstOrderBound_connectionCoeff i j k).const_smul (1 / 4)).smul (UniformFirstOrderBound.const (star (quaternionBasis j) * quaternionBasis k))).neg.congr_of_eq (by
    funext d y; simp only [Frame.antiSelfDualConnectionForm, smul_eq_mul]; congr 2; funext j; congr 1; funext k; congr 1; ring)

end MonopoleEquations.LocalSupremumBound
