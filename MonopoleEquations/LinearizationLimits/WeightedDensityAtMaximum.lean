import MonopoleEquations.LinearizationLimits.ScaledMomentMapBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedDensityMaxBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

def innerCompBilin (L : V →L[ℝ] V) : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ (E := V)) ∘L L

theorem innerCompBilin_apply (L : V →L[ℝ] V) (v v' : V) : innerCompBilin L v v' = ⟪L v, v'⟫ := by
  simp only [innerCompBilin, ContinuousLinearMap.coe_comp', Function.comp_apply]; rfl

theorem innerCompBilin_weightOperator_isParallel {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (n : Fin E.numBlocks → ℝ) {U : Set RealFourSpace} {Γ : Connection V}
    (hΓ : Γ.IsMetricOn U) (hc : ∀ x i β, E.blockProjection β * Γ x i = Γ x i * E.blockProjection β) :
    IsParallelBilinear U Γ Γ (0 : Connection ℝ) (innerCompBilin (E.weightOperator n)) := by
  intro x hx i v v'
  simp only [innerCompBilin_apply]
  rw [weightOperator_apply_comm_of_commute n (Γ x i) (hc x i) v, hΓ.inner_apply_eq_neg x hx i]
  simp

theorem inner_divCovariantDeriv_weightOperator_nonpos_of_isMaxOn [Fact BilinearProductRule] [Fact LocalMaxAndSecondDerivInCoordinates] {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (n : Fin E.numBlocks → ℝ)
    (hpos : ∀ v, 0 ≤ ⟪E.weightOperator n v, v⟫) {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) (he : e.IsSmoothOn U)
    {Γ : Connection V} (hΓ : Γ.IsMetricOn U) (hc : ∀ x i β, E.blockProjection β * Γ x i = Γ x i * E.blockProjection β) {Φ : RealFourSpace → V}
    (hΦ : ContDiffOn ℝ ∞ Φ U) {y : RealFourSpace} (hy : y ∈ U)
    (hmax : ∀ z ∈ U, ⟪E.weightOperator n (Φ z), Φ z⟫ ≤ ⟪E.weightOperator n (Φ y), Φ y⟫) :
    ⟪divCovariantDeriv e Γ Φ y, E.weightOperator n (Φ y)⟫ ≤ 0 := by
  have hbilin : BilinearProductRule := Fact.out
  have hMP : LocalMaxAndSecondDerivInCoordinates := Fact.out
  have hpar := innerCompBilin_weightOperator_isParallel hE n hΓ hc
  have hl := hbilin.traceSecondCovariantDeriv_bilinear he hΓ.contDiffOn hΓ.contDiffOn hpar hΦ hΦ y hy
  have hfun : (fun z => innerCompBilin (E.weightOperator n) (Φ z) (Φ z)) = fun z => ⟪E.weightOperator n (Φ z), Φ z⟫ := by
    funext z; exact innerCompBilin_apply _ _ _
  rw [hfun] at hl
  have hΦy : ContDiffAt ℝ ∞ Φ y := hΦ.contDiffAt (hU.mem_nhds hy)
  have hsm : ContDiffAt ℝ 2 (fun z => ⟪E.weightOperator n (Φ z), Φ z⟫) y := by
    have h1 : ContDiffAt ℝ 2 Φ y := hΦy.of_le (WithTop.coe_le_coe.2 le_top)
    exact ((E.weightOperator n).contDiff.contDiffAt.comp y h1).inner ℝ h1
  have hlm : IsLocalMax (fun z => ⟪E.weightOperator n (Φ z), Φ z⟫) y :=
    Filter.mem_of_superset (hU.mem_nhds hy) fun z hz => hmax z hz
  have hle := (hMP.covariantDeriv_eq_zero_and_nonpos_of_isLocalMax he y hy hsm hlm).2
  rw [hl] at hle
  simp only [innerCompBilin_apply] at hle
  have hs : 0 ≤ ∑ i, ⟪E.weightOperator n (covariantDerivAlong e Γ i Φ y), covariantDerivAlong e Γ i Φ y⟫ :=
    Finset.sum_nonneg fun i _ => hpos _
  rw [inner_weightOperator_left hE, real_inner_comm (E.weightOperator n (Φ y))] at hle
  rw [smul_eq_mul] at hle
  rw [real_inner_comm]
  linarith

theorem mul_sq_norm_scaledMomentMap_le_of_inner_nonpos {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (n : Fin E.numBlocks → ℝ)
    (hcl : ∀ (η : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) v w, ⟪P.imQuaternionTensorAction (fun b => η b) v, w⟫ = ⟪η, P.scaledMomentMap 1 v w⟫)
    (hsy : ∀ (k : Fin E.numBlocks → ℝ) τ v w, P.scaledMomentMap τ ((∑ β, k β • E.blockProjection β) v) w = P.scaledMomentMap τ v ((∑ β, k β • E.blockProjection β) w))
    {m : ℝ} {τ : GaugeFactor r s → ℝ} (hm : ∀ f, m ≤ τ f) (Φ L Ug : V) (Fp η Uf : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (sc : ℝ)
    (hL : L = (sc / 4) • Φ + P.imQuaternionTensorAction (fun a => Fp a) Φ - Ug)
    (hF : Fp = η + Uf + P.scaledMomentMap τ (E.weightOperator n Φ) Φ) (hmax : ⟪L, E.weightOperator n Φ⟫ ≤ 0) :
    m * ‖P.scaledMomentMap 1 (E.weightOperator n Φ) Φ‖ ^ 2 ≤ -(sc / 4) * ⟪E.weightOperator n Φ, Φ⟫ - ⟪η, P.scaledMomentMap 1 (E.weightOperator n Φ) Φ⟫ -
      ⟪Uf, P.scaledMomentMap 1 (E.weightOperator n Φ) Φ⟫ + ⟪Ug, E.weightOperator n Φ⟫ := by
  have hs1 : P.scaledMomentMap 1 Φ (E.weightOperator n Φ) = P.scaledMomentMap 1 (E.weightOperator n Φ) Φ := (hsy (E.blockWeight n) 1 Φ Φ).symm
  have h1 : ⟪L, E.weightOperator n Φ⟫ = (sc / 4) * ⟪E.weightOperator n Φ, Φ⟫ + ⟪Fp, P.scaledMomentMap 1 (E.weightOperator n Φ) Φ⟫ - ⟪Ug, E.weightOperator n Φ⟫ := by
    rw [hL, inner_sub_left, inner_add_left, real_inner_smul_left, hcl, hs1, real_inner_comm Φ]
  have h2 : ⟪Fp, P.scaledMomentMap 1 (E.weightOperator n Φ) Φ⟫ = ⟪η, P.scaledMomentMap 1 (E.weightOperator n Φ) Φ⟫ + ⟪Uf, P.scaledMomentMap 1 (E.weightOperator n Φ) Φ⟫ +
      ⟪P.scaledMomentMap τ (E.weightOperator n Φ) Φ, P.scaledMomentMap 1 (E.weightOperator n Φ) Φ⟫ := by
    rw [hF, inner_add_left, inner_add_left]
  have h3 := mul_sq_norm_le_inner_scaledMomentMap hm (P := P) (E.weightOperator n Φ) Φ
  linarith

theorem le_max_one_div_of_mul_sq_norm_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m cp S H Cμ A f sc : ℝ}
    {Ug w : V} {μ η Uf : F} (hm : 0 < m) (hcp : 0 < cp) (hS : 0 ≤ S) (hH : 0 ≤ H) (hC : 0 ≤ Cμ)
    (hA : 0 ≤ A) (hf : 0 ≤ f)
    (hkey : m * ‖μ‖ ^ 2 ≤ -(sc / 4) * f - ⟪η, μ⟫ - ⟪Uf, μ⟫ + ⟪Ug, w⟫)
    (hsc : |sc| ≤ S) (hη : ‖η‖ ≤ H) (hUf : ‖Uf‖ ≤ 1) (hUg : ‖Ug‖ ≤ 1 / (1 + A)) (hw : ‖w‖ ^ 2 ≤ A * f)
    (hμ : ‖μ‖ ≤ Cμ * f) (hp : cp * f ^ 2 ≤ ‖μ‖ ^ 2) :
    f ≤ max 1 ((S / 4 + (H + 1) * Cμ + 2) / (m * cp)) := by
  have nμ := norm_nonneg μ
  have i1 : -⟪η, μ⟫ ≤ H * (Cμ * f) := by
    have := abs_real_inner_le_norm η μ
    have := neg_le_abs (⟪η, μ⟫)
    have : ‖η‖ * ‖μ‖ ≤ H * (Cμ * f) := mul_le_mul hη hμ nμ hH
    linarith
  have i2 : -⟪Uf, μ⟫ ≤ Cμ * f := by
    have := abs_real_inner_le_norm Uf μ
    have := neg_le_abs (⟪Uf, μ⟫)
    have : ‖Uf‖ * ‖μ‖ ≤ 1 * (Cμ * f) := mul_le_mul hUf hμ nμ zero_le_one
    linarith
  have i3 : ⟪Ug, w⟫ ≤ 1 + f := by
    have h1 := real_inner_le_norm Ug w
    have h2 : ‖Ug‖ * ‖w‖ ≤ 1 / (1 + A) * ‖w‖ := mul_le_mul_of_nonneg_right hUg (norm_nonneg _)
    have h3 := one_div_one_add_mul_le_one_add_of_sq_le hA (norm_nonneg w) hf hw
    linarith
  have i4 : -(sc / 4) * f ≤ S / 4 * f := by
    have := neg_abs_le sc
    nlinarith
  have i5 : m * (cp * f ^ 2) ≤ m * ‖μ‖ ^ 2 := mul_le_mul_of_nonneg_left hp hm.le
  have hq := le_max_of_mul_sq_le_mul_add_one (k := m * cp) (L := S / 4 + (H + 1) * Cμ + 1) (f := f) (mul_pos hm hcp)
    (by positivity) hf (by nlinarith)
  have e : S / 4 + (H + 1) * Cμ + 1 + 1 = S / 4 + (H + 1) * Cμ + 2 := by ring
  rwa [e] at hq

end WeightedDensityMaxBound
end MonopoleEquations
