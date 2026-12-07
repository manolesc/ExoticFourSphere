import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
import MonopoleEquations.BubblingCompactness.RescaledFrame
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthDecayAtInfinity

variable {r s : ℕ}

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, by simp [Frame.flat]⟩⟩

theorem flat_directionalDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (i : Fin 4) (f : RealFourSpace → A)
    (x : RealFourSpace) : Frame.flat.directionalDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

theorem flat_structureCoeff (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have h : ∀ a : Fin 4, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1 : ℝ) := fun _ => rfl
  simp [Frame.structureCoeff, VectorField.lieBracket_eq, h]

theorem contDiffOn_component {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (k : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => A x k) U :=
  (piLpProj (InfinitesimalGaugeAlgebra r s) k).contDiff.comp_contDiffOn hA

theorem contDiffOn_fieldStrength_flat {U : Set RealFourSpace} (hU : IsOpen U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U)
    (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => fieldStrength Frame.flat A x i j) U := by
  have hd : ∀ a k, ContDiffOn ℝ ∞ (fun x => Frame.flat.directionalDeriv a (fun y => A y k) x) U := fun a k =>
    ((contDiffOn_component hA k).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hb : ContDiffOn ℝ ∞ (fun x => InfinitesimalGaugeAlgebra.bracket (A x i) (A x j)) U :=
    (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_component hA i)).clm_apply (contDiffOn_component hA j)
  have := ((hd i j).sub (hd j i)).add hb
  simpa [fieldStrength, flat_structureCoeff] using this

def adjointAction : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] (Fin 4 → (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)) :=
  ContinuousLinearMap.pi fun i => InfinitesimalGaugeAlgebra.bracket ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i

theorem adjointConnection_eq (A : GaugePotential r s) : adjointConnection A = fun x => adjointAction (A x) := rfl

theorem contDiffOn_adjointConnection {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (adjointConnection A) U := by
  rw [adjointConnection_eq]; exact adjointAction.contDiff.comp_contDiffOn hA

theorem contDiffOn_iteratedCovariantDerivAlong_flat {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U : Set RealFourSpace}
    (hU : IsOpen U) {Γ : Connection W} (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong Frame.flat Γ I u) U
  | [] => hu
  | i :: I => by
    have ih := contDiffOn_iteratedCovariantDerivAlong_flat hU hΓ hu I
    exact ((ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).add
      ((contDiffOn_pi.1 hΓ i).clm_apply ih)

theorem eqOn_iteratedCovariantDerivAlong {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    {U : Set RealFourSpace} (hU : IsOpen U) {Γ Γ' : Connection W} {u u' : RealFourSpace → W} (hΓ : EqOn Γ Γ' U)
    (hu : EqOn u u' U) : ∀ I, EqOn (iteratedCovariantDerivAlong e Γ I u) (iteratedCovariantDerivAlong e Γ' I u') U
  | [] => hu
  | i :: I => fun x hx => by
    have ih := eqOn_iteratedCovariantDerivAlong e hU hΓ hu I
    have hev : iteratedCovariantDerivAlong e Γ I u =ᶠ[𝓝 x] iteratedCovariantDerivAlong e Γ' I u' :=
      Filter.eventually_of_mem (hU.mem_nhds hx) ih
    simp only [iteratedCovariantDerivAlong, covariantDerivAlong, Frame.directionalDeriv, hev.fderiv_eq, ih hx, hΓ hx]

theorem eqOn_fieldStrength (e : Frame) {U : Set RealFourSpace} (hU : IsOpen U) {A A' : GaugePotential r s} (h : EqOn A A' U) :
    EqOn (fieldStrength e A) (fieldStrength e A') U := by
  intro x hx
  have hev : ∀ k, (fun y => A y k) =ᶠ[𝓝 x] (fun y => A' y k) := fun k =>
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => by show A y k = A' y k; rw [h hy])
  simp only [fieldStrength, Frame.directionalDeriv, (hev _).fderiv_eq, h hx]

theorem quaternionNegInv_smul (R : ℝ) (x : RealFourSpace) : quaternionNegInv (R • x) = R⁻¹ • quaternionNegInv x := by
  have h1 : toQuaternion (R • x) = R • toQuaternion x := by ext <;> simp [toQuaternion]
  have h2 : ∀ p : ℍ, ofQuaternion (R⁻¹ • p) = R⁻¹ • ofQuaternion p := fun p => by
    ext m; fin_cases m <;> simp [ofQuaternion, quaternionCoords]
  rw [quaternionNegInv, h1, smul_inv₀, ← smul_neg, h2, quaternionNegInv]

theorem fderiv_quaternionNegInv_smul {R : ℝ} (hR : R ≠ 0) (x : RealFourSpace) :
    fderiv ℝ quaternionNegInv (R • x) = (R⁻¹ * R⁻¹) • fderiv ℝ quaternionNegInv x := by
  have h1 := AffineRescaling.fderiv_comp_affine 0 R quaternionNegInv x
  have h2 : (fun y => quaternionNegInv (0 + R • y)) = fun y => R⁻¹ • quaternionNegInv y :=
    funext fun y => by rw [zero_add, quaternionNegInv_smul]
  have h3 : fderiv ℝ (fun y => R⁻¹ • quaternionNegInv y) x = R⁻¹ • fderiv ℝ quaternionNegInv x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := quaternionNegInv) R⁻¹) x
  rw [h2, h3, zero_add] at h1
  rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hR, one_smul]

end FieldStrengthDecayAtInfinity
end MonopoleEquations
