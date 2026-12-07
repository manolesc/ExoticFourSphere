import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescaling

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

abbrev rescaledFrame (e : Frame) (x₀ : RealFourSpace) (ρ : ℝ) : Frame := fun y => e (x₀ + ρ • y)

theorem fderiv_comp_affine (x₀ : RealFourSpace) (ρ : ℝ) (u : RealFourSpace → A) (y : RealFourSpace) :
    fderiv ℝ (fun y => u (x₀ + ρ • y)) y = ρ • fderiv ℝ u (x₀ + ρ • y) := by
  have h := fderiv_comp_smul (𝕜 := ℝ) (f := fun z => u (x₀ + z)) (x := y) ρ
  simp only [fderiv_comp_add_left] at h
  exact h

theorem fderiv_smul_comp_affine (x₀ : RealFourSpace) (ρ c : ℝ) (u : RealFourSpace → A) (y : RealFourSpace) :
    fderiv ℝ (fun y => c • u (x₀ + ρ • y)) y = (c * ρ) • fderiv ℝ u (x₀ + ρ • y) := by
  have h := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun y => u (x₀ + ρ • y)) c) y
  have h2 : (c • fun y => u (x₀ + ρ • y)) = fun y => c • u (x₀ + ρ • y) := rfl
  rw [h2] at h
  rw [h, Pi.smul_apply, fderiv_comp_affine, smul_smul]

theorem directionalDeriv_rescaledFrame (e : Frame) (x₀ : RealFourSpace) (ρ c : ℝ) (i : Fin 4) {u' u : RealFourSpace → A}
    (hu : ∀ y, u' y = c • u (x₀ + ρ • y)) (y : RealFourSpace) :
    (rescaledFrame e x₀ ρ).directionalDeriv i u' y = (c * ρ) • e.directionalDeriv i u (x₀ + ρ • y) := by
  obtain rfl : u' = fun y => c • u (x₀ + ρ • y) := funext hu
  simp only [Frame.directionalDeriv, fderiv_smul_comp_affine, Frame.basisVector, _root_.smul_apply]

theorem structureCoeff_rescaledFrame (e : Frame) (x₀ : RealFourSpace) (ρ : ℝ) (i j k : Fin 4) (y : RealFourSpace) :
    (rescaledFrame e x₀ ρ).structureCoeff i j k y = ρ * e.structureCoeff i j k (x₀ + ρ • y) := by
  have h : VectorField.lieBracket ℝ ((rescaledFrame e x₀ ρ).basisVector i) ((rescaledFrame e x₀ ρ).basisVector j) y =
      ρ • VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) (x₀ + ρ • y) := by
    simp only [VectorField.lieBracket_eq]
    have h1 : ∀ a : Fin 4, (rescaledFrame e x₀ ρ).basisVector a = fun y => e.basisVector a (x₀ + ρ • y) := fun _ => rfl
    rw [h1, h1, fderiv_comp_affine, fderiv_comp_affine]
    simp [smul_sub]
  have h2 : (rescaledFrame e x₀ ρ).coframe y = e.coframe (x₀ + ρ • y) := rfl
  simp only [Frame.structureCoeff]
  rw [h, h2, map_smul]
  simp

theorem connectionCoeff_rescaledFrame (e : Frame) (x₀ : RealFourSpace) (ρ : ℝ) (i j k : Fin 4) (y : RealFourSpace) :
    (rescaledFrame e x₀ ρ).connectionCoeff i j k y = ρ * e.connectionCoeff i j k (x₀ + ρ • y) := by
  simp only [Frame.connectionCoeff, structureCoeff_rescaledFrame]; ring

theorem selfDualConnectionForm_rescaledFrame (e : Frame) (x₀ : RealFourSpace) (ρ : ℝ) (y : RealFourSpace) (i : Fin 4) :
    (rescaledFrame e x₀ ρ).selfDualConnectionForm y i = ρ • e.selfDualConnectionForm (x₀ + ρ • y) i := by
  simp only [Frame.selfDualConnectionForm, connectionCoeff_rescaledFrame, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

theorem antiSelfDualConnectionForm_rescaledFrame (e : Frame) (x₀ : RealFourSpace) (ρ : ℝ) (y : RealFourSpace) (i : Fin 4) :
    (rescaledFrame e x₀ ρ).antiSelfDualConnectionForm y i = ρ • e.antiSelfDualConnectionForm (x₀ + ρ • y) i := by
  simp only [Frame.antiSelfDualConnectionForm, connectionCoeff_rescaledFrame, Finset.smul_sum, smul_smul, smul_neg]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

section
variable {e : Frame} {x₀ : RealFourSpace} {ρ : ℝ} {Γ Γ' : Connection W}

theorem covariantDerivAlong_rescaledFrame (hΓ : ∀ y i, Γ' y i = ρ • Γ (x₀ + ρ • y) i) (c : ℝ) (i : Fin 4) {u' u : RealFourSpace → W}
    (hu : ∀ y, u' y = c • u (x₀ + ρ • y)) (y : RealFourSpace) :
    covariantDerivAlong (rescaledFrame e x₀ ρ) Γ' i u' y = (c * ρ) • covariantDerivAlong e Γ i u (x₀ + ρ • y) := by
  simp only [covariantDerivAlong, directionalDeriv_rescaledFrame e x₀ ρ c i hu, hΓ, hu, _root_.smul_apply, map_smul, smul_add,
    smul_smul]

theorem iteratedCovariantDerivAlong_rescaledFrame (hΓ : ∀ y i, Γ' y i = ρ • Γ (x₀ + ρ • y) i) (w : ℕ) (I : List (Fin 4))
    {s' s : RealFourSpace → W} (hs : ∀ y, s' y = ρ ^ w • s (x₀ + ρ • y)) (y : RealFourSpace) :
    iteratedCovariantDerivAlong (rescaledFrame e x₀ ρ) Γ' I s' y = ρ ^ (I.length + w) • iteratedCovariantDerivAlong e Γ I s (x₀ + ρ • y) := by
  induction I generalizing y with
  | nil => simpa [iteratedCovariantDerivAlong] using hs y
  | cons i I ih =>
    simp only [iteratedCovariantDerivAlong]
    rw [covariantDerivAlong_rescaledFrame hΓ (ρ ^ (I.length + w)) i ih y]
    congr 1
    simp only [List.length_cons]
    ring

theorem jetsBoundedByScale_rescaledFrame_iff (hρ : 0 < ρ) (hΓ : ∀ y i, Γ' y i = ρ • Γ (x₀ + ρ • y) i) (w d : ℕ)
    {s' s : RealFourSpace → W} (hs : ∀ y, s' y = ρ ^ w • s (x₀ + ρ • y)) (y : RealFourSpace) (t : ℝ) :
    JetsBoundedByScale (rescaledFrame e x₀ ρ) Γ' s' w d y (ρ * t) ↔ JetsBoundedByScale e Γ s w d (x₀ + ρ • y) t := by
  unfold JetsBoundedByScale
  refine forall_congr' fun I => imp_congr_right fun _ => ?_
  rw [iteratedCovariantDerivAlong_rescaledFrame hΓ w I hs, norm_smul, mul_pow, Real.norm_of_nonneg (pow_pos hρ _).le]
  exact mul_le_mul_iff_right₀ (pow_pos hρ _)

theorem iteratedCovariantDerivNormSq_rescaledFrame (hρ : 0 < ρ) (hΓ : ∀ y i, Γ' y i = ρ • Γ (x₀ + ρ • y) i) (w k : ℕ)
    {s' s : RealFourSpace → W} (hs : ∀ y, s' y = ρ ^ w • s (x₀ + ρ • y)) (y : RealFourSpace) :
    iteratedCovariantDerivNormSq (rescaledFrame e x₀ ρ) Γ' k s' y = ρ ^ (2 * (k + w)) * iteratedCovariantDerivNormSq e Γ k s (x₀ + ρ • y) := by
  unfold iteratedCovariantDerivNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [iteratedCovariantDerivAlong_rescaledFrame hΓ w _ hs, norm_smul, Real.norm_of_nonneg (pow_pos hρ _).le, List.length_ofFn,
    mul_pow, ← pow_mul, mul_comm (k + w) 2]

theorem firstOrderOperator_rescaledFrame (hΓ : ∀ y i, Γ' y i = ρ • Γ (x₀ + ρ • y) i) (c : ℝ) (γ : Fin 4 → (W →L[ℝ] W'))
    {u' u : RealFourSpace → W} (hu : ∀ y, u' y = c • u (x₀ + ρ • y)) (y : RealFourSpace) :
    covariantFirstOrderOperator (rescaledFrame e x₀ ρ) Γ' γ u' y = (c * ρ) • covariantFirstOrderOperator e Γ γ u (x₀ + ρ • y) := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong_rescaledFrame hΓ c _ hu, map_smul, Finset.smul_sum]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : Frame} {x₀ : RealFourSpace} {ρ : ℝ} {B' B : GaugePotential r s}

theorem fieldStrength_rescaledFrame (hB : ∀ y, B' y = ρ • B (x₀ + ρ • y)) (y : RealFourSpace) :
    fieldStrength (rescaledFrame e x₀ ρ) B' y = (ρ ^ 2) • fieldStrength e B (x₀ + ρ • y) := by
  have h1 : ∀ (i j : Fin 4), (rescaledFrame e x₀ ρ).directionalDeriv i (fun y => ρ • B (x₀ + ρ • y) j) y =
      (ρ * ρ) • e.directionalDeriv i (fun x => B x j) (x₀ + ρ • y) := fun i j =>
    directionalDeriv_rescaledFrame (A := InfinitesimalGaugeAlgebra r s) (u := fun x => B x j) e x₀ ρ ρ i (fun _ => rfl) y
  ext1 i
  ext1 j
  simp only [fieldStrength, h1, structureCoeff_rescaledFrame, hB, PiLp.smul_apply, map_smul, _root_.smul_apply,
    smul_sub, smul_add, Finset.smul_sum, smul_smul, sq]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by congr 1; ring

theorem adjointConnection_rescale (hB : ∀ y, B' y = ρ • B (x₀ + ρ • y)) (y : RealFourSpace) (i : Fin 4) :
    adjointConnection B' y i = ρ • adjointConnection B (x₀ + ρ • y) i := by
  simp [adjointConnection, hB]

theorem gaugeConnection_rescale (P : QuaternionicRepresentation r s V) (hB : ∀ y, B' y = ρ • B (x₀ + ρ • y)) (y : RealFourSpace) (i : Fin 4) :
    P.gaugeConnection B' y i = ρ • P.gaugeConnection B (x₀ + ρ • y) i := by
  simp [QuaternionicRepresentation.gaugeConnection, hB]

theorem positiveSpinorConnection_rescaledFrame (P : QuaternionicRepresentation r s V) (hB : ∀ y, B' y = ρ • B (x₀ + ρ • y)) (y : RealFourSpace) (i : Fin 4) :
    P.positiveSpinorConnection (rescaledFrame e x₀ ρ) B' y i = ρ • P.positiveSpinorConnection e B (x₀ + ρ • y) i := by
  simp [QuaternionicRepresentation.positiveSpinorConnection, hB, selfDualConnectionForm_rescaledFrame, smul_add]

theorem negativeSpinorConnection_rescaledFrame (P : QuaternionicRepresentation r s V) (hB : ∀ y, B' y = ρ • B (x₀ + ρ • y)) (y : RealFourSpace) (i : Fin 4) :
    P.negativeSpinorConnection (rescaledFrame e x₀ ρ) B' y i = ρ • P.negativeSpinorConnection e B (x₀ + ρ • y) i := by
  simp [QuaternionicRepresentation.negativeSpinorConnection, hB, antiSelfDualConnectionForm_rescaledFrame, smul_add]

theorem scaledMomentMap_smul_smul (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (ρ : ℝ) (v w : V) :
    P.scaledMomentMap t (ρ • v) (ρ • w) = (ρ ^ 2) • P.scaledMomentMap t v w := by
  ext1 a
  simp [QuaternionicRepresentation.scaledMomentMap, smul_smul, sq]

theorem curvatureResidual_rescaledFrame (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (hB : ∀ y, B' y = ρ • B (x₀ + ρ • y))
    {Φ' Φ : RealFourSpace → V} (hΦ : ∀ y, Φ' y = ρ • Φ (x₀ + ρ • y)) (y : RealFourSpace) :
    P.curvatureResidual t (rescaledFrame e x₀ ρ) B' Φ' y = (ρ ^ 2) • P.curvatureResidual t e B Φ (x₀ + ρ • y) := by
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength_rescaledFrame hB, hΦ, scaledMomentMap_smul_smul, map_smul, smul_sub]
end

end AffineRescaling
end MonopoleEquations
