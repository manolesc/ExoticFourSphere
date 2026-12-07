import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledRegularity

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def affineRescale (x₀ : RealFourSpace) (ρ : ℝ) (g : RealFourSpace ≃L[ℝ] RealFourSpace) (y : RealFourSpace) : RealFourSpace := x₀ + ρ • g y

def pullbackFrame (e : Frame) (x₀ : RealFourSpace) (ρ : ℝ) (g : RealFourSpace ≃L[ℝ] RealFourSpace) : Frame :=
  fun y => (g.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L e (affineRescale x₀ ρ g y)

theorem fderiv_comp_add_smul (x₀ : RealFourSpace) (ρ : ℝ) (u : RealFourSpace → A) (y : RealFourSpace) :
    fderiv ℝ (fun y => u (x₀ + ρ • y)) y = ρ • fderiv ℝ u (x₀ + ρ • y) := by
  have h := fderiv_comp_smul (𝕜 := ℝ) (f := fun z => u (x₀ + z)) (x := y) ρ
  simp only [fderiv_comp_add_left] at h
  exact h

variable (x₀ : RealFourSpace) (ρ : ℝ) (g : RealFourSpace ≃L[ℝ] RealFourSpace)

theorem fderiv_comp_affineRescale_apply (u : RealFourSpace → A) (y v : RealFourSpace) :
    fderiv ℝ (fun y => u (affineRescale x₀ ρ g y)) y v = ρ • fderiv ℝ u (affineRescale x₀ ρ g y) (g v) := by
  have h := g.comp_right_fderiv (f := fun z => u (x₀ + ρ • z)) (x := y)
  have h2 : ((fun z => u (x₀ + ρ • z)) ∘ g) = fun y => u (affineRescale x₀ ρ g y) := rfl
  rw [h2, fderiv_comp_add_smul] at h
  rw [h]; rfl

theorem pullbackFrame_vec (e : Frame) (i : Fin 4) (y : RealFourSpace) :
    (pullbackFrame e x₀ ρ g).basisVector i y = g.symm (e.basisVector i (affineRescale x₀ ρ g y)) := rfl

theorem pullbackFrame_directionalDeriv_of_eq_smul_comp (e : Frame) (c : ℝ) (i : Fin 4) {u' u : RealFourSpace → A}
    (hu : ∀ y, u' y = c • u (affineRescale x₀ ρ g y)) (y : RealFourSpace) :
    (pullbackFrame e x₀ ρ g).directionalDeriv i u' y = (c * ρ) • e.directionalDeriv i u (affineRescale x₀ ρ g y) := by
  obtain rfl : u' = fun y => c • u (affineRescale x₀ ρ g y) := funext hu
  rw [Frame.directionalDeriv_const_smul]
  simp only [Frame.directionalDeriv, fderiv_comp_affineRescale_apply, pullbackFrame_vec, ContinuousLinearEquiv.apply_symm_apply, smul_smul]

theorem pullbackFrame_coframe (e : Frame) (y : RealFourSpace) :
    (pullbackFrame e x₀ ρ g).coframe y = e.coframe (affineRescale x₀ ρ g y) ∘L (g : RealFourSpace →L[ℝ] RealFourSpace) := by
  simp only [Frame.coframe, pullbackFrame, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearEquiv.symm_symm]

theorem pullbackFrame_structureCoeff (e : Frame) (i j k : Fin 4) (y : RealFourSpace) :
    (pullbackFrame e x₀ ρ g).structureCoeff i j k y = ρ * e.structureCoeff i j k (affineRescale x₀ ρ g y) := by
  have h1 : ∀ (a : Fin 4) v, fderiv ℝ ((pullbackFrame e x₀ ρ g).basisVector a) y v =
      ρ • g.symm (fderiv ℝ (e.basisVector a) (affineRescale x₀ ρ g y) (g v)) := by
    intro a v
    have h := g.symm.comp_fderiv (f := fun y => e.basisVector a (affineRescale x₀ ρ g y)) (x := y)
    have h2 : (g.symm ∘ fun y => e.basisVector a (affineRescale x₀ ρ g y)) = (pullbackFrame e x₀ ρ g).basisVector a := rfl
    rw [h2] at h
    rw [h, ContinuousLinearMap.comp_apply, fderiv_comp_affineRescale_apply, map_smul]; rfl
  have h : VectorField.lieBracket ℝ ((pullbackFrame e x₀ ρ g).basisVector i) ((pullbackFrame e x₀ ρ g).basisVector j) y =
      ρ • g.symm (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) (affineRescale x₀ ρ g y)) := by
    simp only [VectorField.lieBracket_eq, h1, pullbackFrame_vec, ContinuousLinearEquiv.apply_symm_apply,
      map_sub, smul_sub]
  simp only [Frame.structureCoeff]
  rw [h, pullbackFrame_coframe, map_smul]
  simp

theorem pullbackFrame_connectionCoeff (e : Frame) (i j k : Fin 4) (y : RealFourSpace) :
    (pullbackFrame e x₀ ρ g).connectionCoeff i j k y = ρ * e.connectionCoeff i j k (affineRescale x₀ ρ g y) := by
  simp only [Frame.connectionCoeff, pullbackFrame_structureCoeff]; ring

theorem pullbackFrame_selfDualConnectionForm (e : Frame) (y : RealFourSpace) (i : Fin 4) :
    (pullbackFrame e x₀ ρ g).selfDualConnectionForm y i = ρ • e.selfDualConnectionForm (affineRescale x₀ ρ g y) i := by
  simp only [Frame.selfDualConnectionForm, pullbackFrame_connectionCoeff, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

theorem pullbackFrame_volumeDensity (e : Frame) (y : RealFourSpace) :
    (pullbackFrame e x₀ ρ g).volumeDensity y = |(g : RealFourSpace →L[ℝ] RealFourSpace).det| * e.volumeDensity (affineRescale x₀ ρ g y) := by
  have h1 : ((g.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L e (affineRescale x₀ ρ g y)).det =
      (g.symm : RealFourSpace →L[ℝ] RealFourSpace).det * (e (affineRescale x₀ ρ g y)).det := by
    simp only [ContinuousLinearMap.det]
    rw [← LinearMap.det_comp]; rfl
  simp only [Frame.volumeDensity, pullbackFrame, h1, ContinuousLinearEquiv.det_coe_symm, abs_mul, mul_inv, abs_inv, inv_inv]

variable {x₀ ρ g}
section
variable {e : Frame} {Γ Γ' : Connection W}

theorem covariantDerivAlong_pullbackFrame (hΓ : ∀ y i, Γ' y i = ρ • Γ (affineRescale x₀ ρ g y) i) (c : ℝ) (i : Fin 4) {u' u : RealFourSpace → W}
    (hu : ∀ y, u' y = c • u (affineRescale x₀ ρ g y)) (y : RealFourSpace) :
    covariantDerivAlong (pullbackFrame e x₀ ρ g) Γ' i u' y = (c * ρ) • covariantDerivAlong e Γ i u (affineRescale x₀ ρ g y) := by
  simp only [covariantDerivAlong, pullbackFrame_directionalDeriv_of_eq_smul_comp x₀ ρ g e c i hu, hΓ, hu, _root_.smul_apply, map_smul, smul_add,
    smul_smul]

theorem firstOrderOperator_pullbackFrame (hΓ : ∀ y i, Γ' y i = ρ • Γ (affineRescale x₀ ρ g y) i) (c : ℝ) (γ : Fin 4 → (W →L[ℝ] W'))
    {u' u : RealFourSpace → W} (hu : ∀ y, u' y = c • u (affineRescale x₀ ρ g y)) (y : RealFourSpace) :
    covariantFirstOrderOperator (pullbackFrame e x₀ ρ g) Γ' γ u' y = (c * ρ) • covariantFirstOrderOperator e Γ γ u (affineRescale x₀ ρ g y) := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong_pullbackFrame hΓ c _ hu, map_smul, Finset.smul_sum]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : Frame} {B' B : GaugePotential r s}

theorem fieldStrength_pullbackFrame (hB : ∀ y, B' y = ρ • B (affineRescale x₀ ρ g y)) (y : RealFourSpace) :
    fieldStrength (pullbackFrame e x₀ ρ g) B' y = (ρ ^ 2) • fieldStrength e B (affineRescale x₀ ρ g y) := by
  have h1 : ∀ (i j : Fin 4), (pullbackFrame e x₀ ρ g).directionalDeriv i (fun y => ρ • B (affineRescale x₀ ρ g y) j) y =
      (ρ * ρ) • e.directionalDeriv i (fun x => B x j) (affineRescale x₀ ρ g y) := fun i j =>
    pullbackFrame_directionalDeriv_of_eq_smul_comp (A := InfinitesimalGaugeAlgebra r s) (u := fun x => B x j) x₀ ρ g e ρ i (fun _ => rfl) y
  ext1 i
  ext1 j
  simp only [fieldStrength, h1, pullbackFrame_structureCoeff, hB, PiLp.smul_apply, map_smul, _root_.smul_apply,
    smul_sub, smul_add, Finset.smul_sum, smul_smul, sq]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by congr 1; ring

theorem gaugeConnection_rescale (P : QuaternionicRepresentation r s V) (hB : ∀ y, B' y = ρ • B (affineRescale x₀ ρ g y)) (y : RealFourSpace) (i : Fin 4) :
    P.gaugeConnection B' y i = ρ • P.gaugeConnection B (affineRescale x₀ ρ g y) i := by
  simp [QuaternionicRepresentation.gaugeConnection, hB]

theorem positiveSpinorConnection_pullbackFrame (P : QuaternionicRepresentation r s V) (hB : ∀ y, B' y = ρ • B (affineRescale x₀ ρ g y)) (y : RealFourSpace) (i : Fin 4) :
    P.positiveSpinorConnection (pullbackFrame e x₀ ρ g) B' y i = ρ • P.positiveSpinorConnection e B (affineRescale x₀ ρ g y) i := by
  simp [QuaternionicRepresentation.positiveSpinorConnection, hB, pullbackFrame_selfDualConnectionForm, smul_add]

theorem bracket_skew (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply']
  rw [← map_neg, neg_sub]

theorem fieldStrength_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  simp only [fieldStrength, PiLp.toLp_apply]
  rw [bracket_skew (A x j) (A x i)]
  have : ∀ k, e.structureCoeff j i k x • A x k = -(e.structureCoeff i j k x • A x k) := fun k => by
    rw [Frame.structureCoeff_swap e i j k x, neg_smul]
  simp only [this, Finset.sum_neg_distrib]
  abel

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem iteratedCovariantDerivNormSq_one (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq e Γ 1 u x = ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 := by
  simp only [iteratedCovariantDerivNormSq]
  rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [iteratedCovariantDerivAlong, List.ofFn_succ]

theorem jetNormSq_zero (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (y : RealFourSpace) :
    D.jetNormSq P 0 y = ‖fieldStrength D.frame D.potential y‖ ^ 2 + ∑ i, ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor y‖ ^ 2 := by
  simp only [LocalConfiguration.jetNormSq, iteratedCovariantDerivNormSq_zero, LocalConfiguration.fieldStrengthComponent, zero_add, iteratedCovariantDerivNormSq_one, PiLp.norm_sq_eq_of_L2]

theorem contDiffOn_fieldStrength {U : Set RealFourSpace} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fieldStrength e B) U := by
  have hc : ∀ j, ContDiffOn ℝ ∞ (fun y => B y j) U := contDiffOn_piLp_iff.1 hA
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => ?_
  exact (((he.contDiffOn_directionalDeriv (hc j) i).sub (he.contDiffOn_directionalDeriv (hc i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (hc i)).clm_apply (hc j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (hc k))

theorem contDiffOn_gaugeConnection (P : QuaternionicRepresentation r s V) {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (P.gaugeConnection B) U :=
  contDiffOn_pi.2 fun i => P.infinitesimalAction.contDiff.comp_contDiffOn
    ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA)
end

end RescaledRegularity
end MonopoleEquations
