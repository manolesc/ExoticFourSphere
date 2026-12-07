import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCurrents
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace VariableCouplingConformalRescale
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem scaledMomentMap_smul_smul (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (c : ℝ) (v : V) :
    P.scaledMomentMap t (c • v) (c • v) = (c * c) • P.scaledMomentMap t v v := by
  unfold QuaternionicRepresentation.scaledMomentMap
  rw [← WithLp.toLp_smul]
  congr 1
  funext a
  simp [smul_smul]

theorem contDiffOn_smul_iff_of_ne_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace}
    {φ : RealFourSpace → ℝ} {g : RealFourSpace → A} (hφ : ContDiffOn ℝ ∞ φ U) (h0 : ∀ x ∈ U, φ x ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => φ y • g y) U ↔ ContDiffOn ℝ ∞ g U := by
  refine ⟨fun h => ?_, fun h => hφ.smul h⟩
  refine ((hφ.inv h0).smul h).congr fun y hy => ?_
  simp [smul_smul, inv_mul_cancel₀ (h0 y hy)]

theorem rpow_three_halves_mul_self {a : ℝ} (h : 0 < a) : a ^ (3 / 2 : ℝ) * a ^ (3 / 2 : ℝ) = a ^ 3 := by
  rw [← Real.rpow_add h, show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem selfDualFieldStrength_conformalRescale [Fact GaugeConformalChange] {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ} {A : GaugePotential r s}
    (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace} (hx : x ∈ U)
    (hA : DifferentiableAt ℝ A x) :
    selfDualFieldStrength (e.conformalRescale φ) (fun y => φ y • A y) x = φ x ^ 2 • selfDualFieldStrength e A x := by
  simp only [selfDualFieldStrength]
  rw [(Fact.out : GaugeConformalChange).fieldStrength_conformalRescale he hφ hpos x hx hA, map_smul]

theorem sum_inner_smul_scaledMomentMap_momentMap (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (c : ℝ) (v : V) :
    ∑ a, ⟪(c • P.scaledMomentMap t v v) a, P.momentMap v a⟫ = c * P.weightedMomentMapNormSq t v := by
  rw [QuaternionicRepresentation.weightedMomentMapNormSq_eq_sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PiLp.smul_apply, real_inner_smul_left]
  rfl

theorem isVariableCouplingSolutionOn_one_iff_isSolutionOn (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (Φ : RealFourSpace → V) :
    P.IsVariableCouplingSolutionOn t (fun _ => 1) e U A Φ ↔ P.IsSolutionOn t e U 0 A Φ := by
  constructor
  · intro h
    exact ⟨h.contDiffOn_potential, h.contDiffOn_section, fun x hx => by simp [QuaternionicRepresentation.curvatureResidual, h.fieldStrength_eq x hx], h.chiralOperator_eq_zero⟩
  · intro h
    refine ⟨h.contDiffOn_potential, h.contDiffOn_section, fun x hx => ?_, h.chiralOperator_eq_zero⟩
    have := h.curvatureResidual_eq x hx
    simp only [QuaternionicRepresentation.curvatureResidual, Pi.zero_apply] at this
    rw [one_smul]; exact sub_eq_zero.1 this

theorem divCovariantDeriv_normSq_of_isVariableCouplingSolutionOn [Fact SpinorSecondOrderCurvatureIdentities] {P : QuaternionicRepresentation r s V} {t : GaugeFactor r s → ℝ} {e : Frame} {U : Set RealFourSpace}
    {T : RealFourSpace → ℝ} {A : GaugePotential r s} {Φ : RealFourSpace → V} (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U)
    (h : P.IsVariableCouplingSolutionOn t T e U A Φ) : ∀ x ∈ U, divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖Φ y‖ ^ 2) x =
      2 * ‖covariantDeriv e (P.positiveSpinorConnection e A) Φ x‖ ^ 2 + e.scalarCurvature x / 2 * ‖Φ x‖ ^ 2 + 2 * T x * P.weightedMomentMapNormSq t (Φ x) := by
  intro x hx
  have hs : P.IsSolutionOn t e U (fun y => (T y - 1) • P.scaledMomentMap t (Φ y) (Φ y)) A Φ :=
    ⟨h.contDiffOn_potential, h.contDiffOn_section, fun y hy => by simp only [QuaternionicRepresentation.curvatureResidual, h.fieldStrength_eq y hy, sub_smul, one_smul], h.chiralOperator_eq_zero⟩
  rw [((Fact.out : SpinorSecondOrderCurvatureIdentities).divCovariantDeriv_of_isSolutionOn hP he hs x hx).2, sum_inner_smul_scaledMomentMap_momentMap]
  ring

theorem isVariableCouplingSolutionOn_mul_iff_conformalRescale [Fact GaugeConformalChange] {P : QuaternionicRepresentation r s V} {t : GaugeFactor r s → ℝ} {e : Frame} {U : Set RealFourSpace}
    {φ T : RealFourSpace → ℝ} {A : GaugePotential r s} {Φ : RealFourSpace → V} (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) :
    P.IsVariableCouplingSolutionOn t (fun y => T y * φ y) e U A Φ ↔
      P.IsVariableCouplingSolutionOn t T (e.conformalRescale φ) U (fun y => φ y • A y) fun y => φ y ^ (3 / 2 : ℝ) • Φ y := by
  have h0 : ∀ x ∈ U, φ x ≠ 0 := fun x hx => (hpos x hx).ne'
  have h32 : ContDiffOn ℝ ∞ (fun y => φ y ^ (3 / 2 : ℝ)) U := hφ.rpow_const_of_ne h0
  have h32' : ∀ x ∈ U, φ x ^ (3 / 2 : ℝ) ≠ 0 := fun x hx => (Real.rpow_pos_of_pos (hpos x hx) _).ne'
  have hG := (Fact.out : GaugeConformalChange)
  constructor
  · intro h
    refine ⟨hφ.smul h.contDiffOn_potential, h32.smul h.contDiffOn_section, fun x hx => ?_, fun x hx => ?_⟩
    · rw [selfDualFieldStrength_conformalRescale he hφ hpos hx (he.differentiableAt h.contDiffOn_potential hx), h.fieldStrength_eq x hx, smul_smul,
        scaledMomentMap_smul_smul, smul_smul, rpow_three_halves_mul_self (hpos x hx)]
      congr 1; ring
    · rw [(hG.chiralOperator_conformalRescale hP he hφ hpos x hx (he.differentiableAt h.contDiffOn_section hx)).1, h.chiralOperator_eq_zero x hx, smul_zero]
  · intro h
    have hA : ContDiffOn ℝ ∞ A U := (contDiffOn_smul_iff_of_ne_zero hφ h0).1 h.contDiffOn_potential
    have hΦ : ContDiffOn ℝ ∞ Φ U := (contDiffOn_smul_iff_of_ne_zero h32 h32').1 h.contDiffOn_section
    refine ⟨hA, hΦ, fun x hx => ?_, fun x hx => ?_⟩
    · have := h.fieldStrength_eq x hx
      rw [selfDualFieldStrength_conformalRescale he hφ hpos hx (he.differentiableAt hA hx), scaledMomentMap_smul_smul, smul_smul, rpow_three_halves_mul_self (hpos x hx)] at this
      refine smul_right_injective _ (pow_ne_zero 2 (h0 x hx)) ?_
      simp only [this, smul_smul]
      congr 1; ring
    · have := h.chiralOperator_eq_zero x hx
      rw [(hG.chiralOperator_conformalRescale hP he hφ hpos x hx (he.differentiableAt hΦ hx)).1] at this
      exact (smul_eq_zero.1 this).resolve_left (Real.rpow_pos_of_pos (hpos x hx) _).ne'

theorem chiralOperator_smul {P : QuaternionicRepresentation r s V} {e : Frame} {A : GaugePotential r s} {ρ : RealFourSpace → ℝ} {Ψ : RealFourSpace → V} {x : RealFourSpace}
    (hρ : DifferentiableAt ℝ ρ x) (hΨ : DifferentiableAt ℝ Ψ x) :
    P.chiralOperator e A (fun y => ρ y • Ψ y) x = ρ x • P.chiralOperator e A Ψ x + ∑ k, e.directionalDeriv k ρ x • P.symbol k (Ψ x) := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong_smul hρ hΨ, map_add, map_smul, Finset.sum_add_distrib,
    Finset.smul_sum]
  rw [add_comm]

theorem directionalDeriv_exp_neg_div_four {e : Frame} {f : RealFourSpace → ℝ} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (k : Fin 4) :
    e.directionalDeriv k (fun y => Real.exp (-f y / 4)) x = -(1 / 4 : ℝ) * Real.exp (-f x / 4) * e.directionalDeriv k f x := by
  have hg : (fun y => -f y / 4) = fun y => (-1 / 4 : ℝ) • f y := by funext y; simp; ring
  have hgd : DifferentiableAt ℝ (fun y => -f y / 4) x := by fun_prop
  rw [Frame.directionalDeriv, fderiv_exp hgd, FunLike.coe_smul, Pi.smul_apply, ← Frame.directionalDeriv, hg, Frame.directionalDeriv_const_smul]
  simp; ring

theorem isConformallyRescaledSolutionOn_iff_conformalRescale [Fact GaugeConformalChange] {P : QuaternionicRepresentation r s V} {t : GaugeFactor r s → ℝ} {e : Frame} {U : Set RealFourSpace}
    {f : RealFourSpace → ℝ} {A : GaugePotential r s} {Ψ : RealFourSpace → V} (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) : (P.IsConformallyRescaledSolutionOn t f e U A Ψ ↔
      P.IsSolutionOn t (e.conformalRescale fun y => Real.exp (f y / 2)) U 0 (fun y => Real.exp (f y / 2) • A y)
        fun y => Real.exp (f y / 2) • Ψ y) := by
  have hG := (Fact.out : GaugeConformalChange)
  set φ : RealFourSpace → ℝ := fun y => Real.exp (f y / 2) with hφdef
  have hφ : ContDiffOn ℝ ∞ φ U := (hf.div_const 2).exp
  have hpos : ∀ x ∈ U, 0 < φ x := fun x _ => Real.exp_pos _
  have h0 : ∀ x ∈ U, φ x ≠ 0 := fun x hx => (hpos x hx).ne'
  have hfun : (fun y => φ y ^ (3 / 2 : ℝ) • (Real.exp (-f y / 4) • Ψ y)) = fun y => φ y • Ψ y := by
    funext y
    rw [smul_smul, hφdef]
    simp only
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 2; ring
  have hDx : ∀ x ∈ U, DifferentiableAt ℝ Ψ x → P.chiralOperator (e.conformalRescale φ) (fun y => φ y • A y)
      (fun y => φ y • Ψ y) x = φ x ^ (5 / 2 : ℝ) • (Real.exp (-f x / 4) •
        (P.chiralOperator e A Ψ x - (1 / 4 : ℝ) • ∑ k, e.directionalDeriv k f x • P.symbol k (Ψ x))) := by
    intro x hx hΨ
    have hfx : DifferentiableAt ℝ f x := he.differentiableAt hf hx
    have hρ : DifferentiableAt ℝ (fun y => Real.exp (-f y / 4)) x := by fun_prop
    rw [← hfun, (hG.chiralOperator_conformalRescale (A := A) (Φ := fun y => Real.exp (-f y / 4) • Ψ y) hP he hφ hpos x hx
      (hρ.smul hΨ)).1, chiralOperator_smul hρ hΨ]
    congr 1
    rw [smul_sub, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [directionalDeriv_exp_neg_div_four hfx, smul_smul, smul_smul, ← neg_smul]
    congr 1; ring
  have hne : ∀ x ∈ U, φ x ^ (5 / 2 : ℝ) • Real.exp (-f x / 4) ≠ 0 := fun x hx =>
    smul_ne_zero (Real.rpow_pos_of_pos (hpos x hx) _).ne' (Real.exp_pos _).ne'
  constructor
  · intro h
    refine ⟨hφ.smul h.contDiffOn_potential, hφ.smul h.contDiffOn_section, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [QuaternionicRepresentation.curvatureResidual, Pi.zero_apply]
      rw [selfDualFieldStrength_conformalRescale he hφ hpos hx (he.differentiableAt h.contDiffOn_potential hx), scaledMomentMap_smul_smul, h.fieldStrength_eq x hx, sq, sub_self]
    · rw [hDx x hx (he.differentiableAt h.contDiffOn_section hx), h.chiralOperator_eq x hx, sub_self, smul_zero, smul_zero]
  · intro h
    have hA : ContDiffOn ℝ ∞ A U := (contDiffOn_smul_iff_of_ne_zero hφ h0).1 h.contDiffOn_potential
    have hΨ : ContDiffOn ℝ ∞ Ψ U := (contDiffOn_smul_iff_of_ne_zero hφ h0).1 h.contDiffOn_section
    refine ⟨hA, hΨ, fun x hx => ?_, fun x hx => ?_⟩
    · have := h.curvatureResidual_eq x hx
      simp only [QuaternionicRepresentation.curvatureResidual, Pi.zero_apply] at this
      rw [selfDualFieldStrength_conformalRescale he hφ hpos hx (he.differentiableAt hA hx), scaledMomentMap_smul_smul, ← sq, sub_eq_zero] at this
      exact smul_right_injective _ (pow_ne_zero 2 (h0 x hx)) this
    · have := h.chiralOperator_eq_zero x hx
      rw [hDx x hx (he.differentiableAt hΨ hx), smul_smul] at this
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (hne x hx))

end VariableCouplingConformalRescale

theorem variableCouplingIdentities_holds [Fact SpinorSecondOrderCurvatureIdentities] [Fact GaugeConformalChange] : VariableCouplingIdentities where
  isVariableCouplingSolutionOn_mul_iff_conformalRescale hP he hφ hpos := VariableCouplingConformalRescale.isVariableCouplingSolutionOn_mul_iff_conformalRescale hP he hφ hpos
  isVariableCouplingSolutionOn_one_iff P t e U A Φ := VariableCouplingConformalRescale.isVariableCouplingSolutionOn_one_iff_isSolutionOn P t e U A Φ
  isConformallyRescaledSolutionOn_iff hP he hf := VariableCouplingConformalRescale.isConformallyRescaledSolutionOn_iff_conformalRescale hP he hf
  divCovariantDeriv_norm_sq_eq hP he h := VariableCouplingConformalRescale.divCovariantDeriv_normSq_of_isVariableCouplingSolutionOn hP he h

instance instFactVariableCouplingIdentities [Fact SpinorSecondOrderCurvatureIdentities] [Fact GaugeConformalChange] :
    Fact VariableCouplingIdentities := ⟨variableCouplingIdentities_holds⟩

end MonopoleEquations
