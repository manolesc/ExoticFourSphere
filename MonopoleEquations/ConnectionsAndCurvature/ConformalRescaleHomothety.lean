import MonopoleEquations.ConnectionsAndCurvature.ConformalRescaleChiralOperator
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConformalRescaleEquations

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem chiralOperator_const_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (k : ℝ) (x : RealFourSpace) :
    P.chiralOperator e A (fun y => k • Φ y) x = k • P.chiralOperator e A Φ x := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong_const_smul, map_smul, Finset.smul_sum]

theorem scaledMomentMap_smul_smul (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (c : ℝ) (v : V) :
    P.scaledMomentMap t (c • v) (c • v) = c ^ 2 • P.scaledMomentMap t v v := by
  refine PiLp.ext fun a => ?_
  simp only [QuaternionicRepresentation.scaledMomentMap, map_smul, smul_apply, PiLp.smul_apply, PiLp.toLp_apply]
  rw [smul_smul, pow_two]

theorem isSolutionOn_conformalRescale_const [Fact MetricConformalChange] {P : QuaternionicRepresentation r s V} {t : GaugeFactor r s → ℝ} {e : Frame} {U : Set RealFourSpace}
    {η : RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {A : GaugePotential r s} {Φ : RealFourSpace → V} {c : ℝ} (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U)
    (hc : 0 < c) (hs : P.IsSolutionOn t e U η A Φ) :
    P.IsSolutionOn t (e.conformalRescale fun _ => c) U (fun y => c ^ 2 • η y) (fun y => c • A y) fun y => c • Φ y := by
  refine ⟨hs.contDiffOn_potential.const_smul c, hs.contDiffOn_section.const_smul c, fun x hx => ?_, fun x hx => ?_⟩
  · have hA : DifferentiableAt ℝ A x := he.differentiableAt hs.contDiffOn_potential hx
    have h := fieldStrength_conformalRescale_smul (φ := fun _ => c) he contDiffOn_const (fun _ _ => hc) hx hA
    have h2 := hs.curvatureResidual_eq x hx
    first
      | (simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength] at h2 ⊢
         rw [h, scaledMomentMap_smul_smul, map_smul, ← smul_sub, h2])
      | (simp only [QuaternionicRepresentation.curvatureResidual] at h2 ⊢
         rw [h, scaledMomentMap_smul_smul, map_smul, ← smul_sub, h2])
  · have hΦ : DifferentiableAt ℝ (fun y => c ^ (-(1 / 2) : ℝ) • Φ y) x :=
      (he.differentiableAt hs.contDiffOn_section hx).const_smul _
    have h := (chiralOperator_conformalRescale (φ := fun _ => c) (A := A) hP he contDiffOn_const (fun _ _ => hc) hx hΦ).1
    have hf : (fun y => c ^ (3 / 2 : ℝ) • c ^ (-(1 / 2) : ℝ) • Φ y) = fun y => c • Φ y := by
      funext y
      rw [smul_smul, ← Real.rpow_add hc]
      norm_num
    rw [hf] at h
    rw [h, chiralOperator_const_smul, hs.chiralOperator_eq_zero x hx, smul_zero, smul_zero]
end

theorem isTransition_homothety [Fact MetricConformalChange] [Fact LeftRightMulIsDoubleCover] {r s : ℕ} {e : Frame} {U : Set RealFourSpace} (z : RealFourSpace) {c : ℝ}
    (he : e.IsSmoothOn U) (hc : 0 < c) :
    IsTransition (r := r) (s := s) (Frame.conformalRescale (fun x => e (z + c • x)) fun _ => c⁻¹)
      ((fun x => z + c • x) ⁻¹' U) e U (fun x => z + c • x) fun _ => 1 := by
  have hψ : ContDiff ℝ ∞ (fun x : RealFourSpace => z + c • x) := contDiff_const.add (contDiff_id.const_smul c)
  have hO : SpinGaugeMonoid.frameChange (fun _ => (1 : SpinGaugeMonoid r s)) = fun _ => 1 := by
    funext x
    simp only [SpinGaugeMonoid.frameChange, Prod.fst_one, Prod.snd_one, star_one]
    exact (Fact.out : LeftRightMulIsDoubleCover).2.1
  have he1 : Frame.IsSmoothOn (fun x => e (z + c • x)) ((fun x => z + c • x) ⁻¹' U) :=
    ⟨he.isOpen.preimage hψ.continuous, he.contDiffOn.comp hψ.contDiffOn fun _ hx => hx,
      fun x hx => he.isInvertible _ hx⟩
  refine ⟨⟨(Fact.out : MetricConformalChange).isSmoothOn_conformalRescale he1 contDiffOn_const (fun _ _ => inv_pos.mpr hc), he,
    hψ.contDiffOn, fun _ hx => hx, ?_, ?_⟩, contDiffOn_const, fun _ _ => one_mem _⟩
  · intro x _ v
    rw [hO]
    rfl
  · intro x _
    rw [hO]
    have hd : HasFDerivAt (fun x : RealFourSpace => z + c • x) (c • ContinuousLinearMap.id ℝ RealFourSpace) x :=
      ((hasFDerivAt_id x).const_smul c).const_add z
    rw [hd.fderiv]
    ext1 v
    simp [Frame.conformalRescale, smul_smul, hc.ne']

end ConformalRescaleEquations
end MonopoleEquations
