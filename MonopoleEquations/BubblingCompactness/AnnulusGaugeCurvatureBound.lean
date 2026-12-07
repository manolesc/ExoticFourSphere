import MonopoleEquations.BubblingCompactness.AnnulusGaugeExistence
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugeGluing

def rescaleAt (p : RealFourSpace) (ρ : ℝ) (y : RealFourSpace) : RealFourSpace := p + ρ • y
def constSmulId (ρ : ℝ) : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun _ => ρ • ContinuousLinearMap.id ℝ RealFourSpace

theorem contDiff_rescaleAt (p : RealFourSpace) (ρ : ℝ) : ContDiff ℝ ∞ (rescaleAt p ρ) := by
  unfold rescaleAt; fun_prop

theorem fderiv_rescaleAt (p : RealFourSpace) (ρ : ℝ) (y : RealFourSpace) :
    fderiv ℝ (rescaleAt p ρ) y = ρ • ContinuousLinearMap.id ℝ RealFourSpace :=
  (((hasFDerivAt_id y).const_smul ρ).const_add p).fderiv

theorem fderiv_rescaleAt_comp_flat (p : RealFourSpace) (ρ : ℝ) (y : RealFourSpace) :
    fderiv ℝ (rescaleAt p ρ) y ∘L Frame.flat y = Frame.flat (rescaleAt p ρ y) ∘L constSmulId ρ y := by
  simp [Frame.flat, fderiv_rescaleAt, constSmulId]

theorem mem_annulus_iff {p x : RealFourSpace} {a b : ℝ} : x ∈ annulus p a b ↔ a < ‖x - p‖ ∧ ‖x - p‖ < b := by
  simp only [annulus, mem_diff, mem_ball_iff_norm, mem_closedBall_iff_norm, not_le]
  exact and_comm

theorem norm_rescaleAt_sub {p : RealFourSpace} {ρ : ℝ} (hρ : 0 < ρ) (y : RealFourSpace) : ‖rescaleAt p ρ y - p‖ = ρ * ‖y‖ := by
  simp [rescaleAt, norm_smul, abs_of_pos hρ]

theorem cotangentTensorMap_smul_id {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (ρ : ℝ) (w : CotangentTensor W) :
    pullbackTensorMap (ρ • ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ W) w = ρ • w := by
  ext i
  simp [pullbackTensorMap]

theorem matrixEntry_smul_id (ρ : ℝ) (m i : Fin 4) :
    matrixEntry (ρ • ContinuousLinearMap.id ℝ RealFourSpace) m i = if m = i then ρ else 0 := by
  simp [matrixEntry]

end AnnulusGaugeGluing

open AnnulusGaugeGluing in
theorem annulusGaugeBoundedByCurvature [Fact HalfAnnulusGaugeExists] [Fact OscillationLeDerivBound] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact CurvatureGaugeCovariant]
    [Fact FieldStrengthPullbackNaturality] : AnnulusGaugeBoundedByCurvature := by
  intro r s
  obtain ⟨C, ε, hC, hε, hcore⟩ := exists_gaugeTransform_le_of_fieldStrength_le r s
  refine ⟨C, ε, hC, hε, ?_⟩
  intro A p ρ δ hρ hδ hA hF
  have PC := (Fact.out : FieldStrengthPullbackNaturality)
  have P1 := PC r s Frame.flat Frame.flat (annulus 0 (1 / 2) 2) (annulus p (ρ / 2) (2 * ρ)) (rescaleAt p ρ)
    (constSmulId ρ) A (flat_isSmoothOn (isOpen_annulus _ _ _)) (flat_isSmoothOn (isOpen_annulus _ _ _))
    (contDiff_rescaleAt p ρ).contDiffOn (fun y hy => by
      obtain ⟨h1, h2⟩ := mem_annulus_zero_iff.1 hy
      refine mem_annulus_iff.2 ⟨?_, ?_⟩ <;> rw [norm_rescaleAt_sub hρ] <;> nlinarith)
    (fun y _ => fderiv_rescaleAt_comp_flat p ρ y) hA
  have hFt : ∀ y ∈ annulus 0 (1 / 2) 2, ∀ i j,
      ‖fieldStrength Frame.flat (pullbackPotential A (rescaleAt p ρ) (constSmulId ρ)) y i j‖ ≤ δ := by
    intro y hy i j
    rw [P1.2.1 y hy i j]
    simp only [constSmulId, matrixEntry_smul_id, ite_mul, zero_mul, mul_ite, mul_zero, ite_smul, zero_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hψ : rescaleAt p ρ y ∈ annulus p (ρ / 2) (2 * ρ) := by
      obtain ⟨h1, h2⟩ := mem_annulus_zero_iff.1 hy
      refine mem_annulus_iff.2 ⟨?_, ?_⟩ <;> rw [norm_rescaleAt_sub hρ] <;> nlinarith
    have := hF _ hψ i j
    calc ρ * ρ * ‖fieldStrength Frame.flat A (rescaleAt p ρ y) i j‖ ≤ ρ * ρ * (δ / ρ ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = δ := by field_simp
  obtain ⟨gt, hgt, hgtB⟩ := hcore _ δ hδ P1.1 hFt
  let g : RealFourSpace → GaugeAmbientAlgebra r s := fun x => gt (ρ⁻¹ • (x - p))
  have hmap : ∀ x ∈ annulus p (2 * ρ / 3) (3 * ρ / 2), ρ⁻¹ • (x - p) ∈ annulus (0 : RealFourSpace) (2 / 3) (3 / 2) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_annulus_iff.1 hx
    have e : ‖ρ⁻¹ • (x - p)‖ = ‖x - p‖ / ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), inv_mul_eq_div]
    refine mem_annulus_zero_iff.2 ⟨?_, ?_⟩ <;> rw [e]
    · rw [lt_div_iff₀ hρ]; linarith
    · rw [div_lt_iff₀ hρ]; linarith
  have hgU : IsSmoothUnitaryOn g (annulus p (2 * ρ / 3) (3 * ρ / 2)) :=
    ⟨hgt.contDiffOn.comp (by fun_prop : ContDiff ℝ ∞ (fun x : RealFourSpace => ρ⁻¹ • (x - p))).contDiffOn hmap,
      fun x hx => hgt.mem_unitary _ (hmap x hx)⟩
  refine ⟨g, hgU, fun x hx => ?_⟩
  have hsub : annulus p (2 * ρ / 3) (3 * ρ / 2) ⊆ annulus p (ρ / 2) (2 * ρ) := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_annulus_iff.1 hx
    exact mem_annulus_iff.2 ⟨by linarith, by linarith⟩
  have hPC := PC r s Frame.flat Frame.flat (annulus 0 (2 / 3) (3 / 2)) (annulus p (2 * ρ / 3) (3 * ρ / 2))
    (rescaleAt p ρ) (constSmulId ρ) A (flat_isSmoothOn (isOpen_annulus _ _ _)) (flat_isSmoothOn (isOpen_annulus _ _ _))
    (contDiff_rescaleAt p ρ).contDiffOn (fun y hy => by
      obtain ⟨h1, h2⟩ := mem_annulus_zero_iff.1 hy
      refine mem_annulus_iff.2 ⟨?_, ?_⟩ <;> rw [norm_rescaleAt_sub hρ] <;> nlinarith)
    (fun y _ => fderiv_rescaleAt_comp_flat p ρ y) (hA.mono hsub)
  have hgψ : g ∘ rescaleAt p ρ = gt := funext fun y => by
    simp [g, rescaleAt, smul_smul, inv_mul_cancel₀ hρ.ne']
  set y := ρ⁻¹ • (x - p)
  have hy := hmap x hx
  have hψy : rescaleAt p ρ y = x := by
    simp [y, rescaleAt, smul_smul, mul_inv_cancel₀ hρ.ne']
  have e := hPC.2.2.2 g hgU.contDiffOn hy
  rw [hgψ] at e
  have e2 : pullbackPotential (gaugeTransform Frame.flat g A) (rescaleAt p ρ) (constSmulId ρ) y = ρ • gaugeTransform Frame.flat g A x := by
    rw [pullbackPotential, constSmulId, cotangentTensorMap_smul_id, hψy]
  rw [e2] at e
  have hb := hgtB y hy
  rw [← e, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hb
  rw [le_div_iff₀ hρ]
  linarith

instance instFactAnnulusGaugeBoundedByCurvature
    [Fact HalfAnnulusGaugeExists] [Fact OscillationLeDerivBound] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] :
    Fact AnnulusGaugeBoundedByCurvature := ⟨annulusGaugeBoundedByCurvature⟩

end MonopoleEquations
