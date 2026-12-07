import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace OperatorCoefficientsAlongPath

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace}

theorem contDiffOn_slice {F : ℝ × RealFourSpace → A} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (t : ℝ) :
    ContDiffOn ℝ ∞ (fun x => F (t, x)) U :=
  h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => ⟨mem_univ _, hx⟩)

theorem contDiffOn_fderiv_slice (hU : IsOpen U) {F : ℝ × RealFourSpace → A} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => F (z.1, y)) z.2) (univ ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  have hS : univ ×ˢ U ∈ 𝓝 (t, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have hF : ContDiffAt ℝ ∞ F (t, x) := h.contDiffAt hS
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.fderiv (f := fun (z : ℝ × RealFourSpace) y => F (z.1, y)) (g := Prod.snd) ?_ contDiffAt_snd
    FrameVectorFieldBracket.infty_add_one_le
  have hg : ContDiff ℝ ∞ (fun p : (ℝ × RealFourSpace) × RealFourSpace => (p.1.1, p.2)) := by fun_prop
  exact hF.comp (x := ((t, x), x)) hg.contDiffAt

variable {e : ℝ → Frame} (hU : IsOpen U) (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
  (hinv : ∀ t, ∀ x ∈ U, (e t x).IsInvertible)
include he

theorem contDiffOn_frameVec (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).basisVector i z.2) (univ ×ˢ U) :=
  he.clm_apply contDiffOn_const

include hU in
theorem contDiffOn_directionalDeriv {F : ℝ × RealFourSpace → A} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).directionalDeriv i (fun y => F (z.1, y)) z.2) (univ ×ˢ U) :=
  (contDiffOn_fderiv_slice hU h).clm_apply (contDiffOn_frameVec he i)

include hU hinv in
theorem contDiffOn_coframe : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).coframe z.2) (univ ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  obtain ⟨M, hM⟩ := hinv t x hx
  have hS : univ ×ˢ U ∈ 𝓝 (t, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e t x) := hM ▸ contDiffAt_map_inverse M
  exact (h1.comp (t, x) (he.contDiffAt hS)).contDiffWithinAt

include hU hinv in
theorem contDiffOn_structureCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).structureCoeff i j k z.2) (univ ×ˢ U) := by
  have hb : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
      VectorField.lieBracket ℝ ((e z.1).basisVector i) ((e z.1).basisVector j) z.2) (univ ×ˢ U) :=
    ((contDiffOn_fderiv_slice hU (contDiffOn_frameVec he j)).clm_apply (contDiffOn_frameVec he i)).sub
      ((contDiffOn_fderiv_slice hU (contDiffOn_frameVec he i)).clm_apply (contDiffOn_frameVec he j))
  exact (contDiffOn_piLp_iff.mp ((contDiffOn_coframe hU he hinv).clm_apply hb)) k

include hU hinv in
theorem contDiffOn_connectionCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).connectionCoeff i j k z.2) (univ ×ˢ U) :=
  (((contDiffOn_structureCoeff hU he hinv i j k).sub (contDiffOn_structureCoeff hU he hinv i k j)).sub (contDiffOn_structureCoeff hU he hinv j k i)).div_const 2

include hU hinv in
theorem contDiffOn_selfDualConnectionForm (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).selfDualConnectionForm z.2 i) (univ ×ˢ U) :=
  ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((contDiffOn_connectionCoeff hU he hinv i j k).div_const 4).smul contDiffOn_const

include hU hinv in
theorem contDiffOn_antiSelfDualConnectionForm (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).antiSelfDualConnectionForm z.2 i) (univ ×ˢ U) :=
  (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((contDiffOn_connectionCoeff hU he hinv i j k).div_const 4).smul contDiffOn_const).neg

include hU hinv in
theorem contDiffOn_connection_cotangentTensor {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Γ : ℝ → Connection W}
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Γ z.1 z.2 i) (univ ×ˢ U)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (Γ z.1).cotangentTensor (e z.1) z.2 i) (univ ×ˢ U) := by
  unfold Connection.cotangentTensor
  exact contDiffOn_piLpCLM fun j => ((hΓ i).clm_comp contDiffOn_const).sub
    (ContDiffOn.sum fun k _ => (contDiffOn_connectionCoeff hU he hinv i j k).smul contDiffOn_const)

include hU hinv in
theorem contDiffOn_fieldStrength {r s : ℕ} {Ap : ℝ → GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Ap z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => fieldStrength (e z.1) (Ap z.1) z.2) (univ ×ˢ U) := by
  have hc : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Ap z.1 z.2 j) (univ ×ˢ U) :=
    fun j => contDiffOn_piLp_iff.mp hA j
  unfold fieldStrength
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => ?_
  exact (((contDiffOn_directionalDeriv hU he (hc j) i).sub (contDiffOn_directionalDeriv hU he (hc i) j)).add
    ((contDiffOn_const (c := (InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] _ →L[ℝ] _)).clm_apply (hc i)).clm_apply (hc j))).sub
    (ContDiffOn.sum fun k _ => (contDiffOn_structureCoeff hU he hinv i j k).smul (hc k))

include hU hinv in
theorem contDiffOn_selfDualFieldStrength {r s : ℕ} {Ap : ℝ → GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => Ap z.1 z.2) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => selfDualFieldStrength (e z.1) (Ap z.1) z.2) (univ ×ˢ U) :=
  contDiffOn_const.clm_apply (contDiffOn_fieldStrength hU he hinv hA)

end OperatorCoefficientsAlongPath
end MonopoleEquations
