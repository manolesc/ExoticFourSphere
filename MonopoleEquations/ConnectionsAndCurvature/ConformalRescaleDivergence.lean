import MonopoleEquations.ConnectionsAndCurvature.ConformalRescaleFieldStrength
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConformalRescaleEquations

theorem directionalDeriv_pow {e : Frame} {φ : RealFourSpace → ℝ} {x : RealFourSpace} (hφ : DifferentiableAt ℝ φ x) (n : ℕ) (i : Fin 4) :
    e.directionalDeriv i (fun y => φ y ^ n) x = (n * φ x ^ (n - 1)) * e.directionalDeriv i φ x := by
  unfold Frame.directionalDeriv
  rw [(hφ.hasFDerivAt.pow n).fderiv]
  simp [nsmul_eq_mul]

section
variable [Fact MetricConformalChange] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
  {U : Set RealFourSpace} {φ : RealFourSpace → ℝ} {Γ : Connection W}

theorem cotangentTensor_conformalRescale (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace}
    (hx : x ∈ U) (w : CotangentTensor W) (i j : Fin 4) :
    Connection.cotangentTensor (fun y => φ y • Γ y) (e.conformalRescale φ) x i w j = φ x • Connection.cotangentTensor Γ e x i w j -
      (if i = j then ∑ k, e.directionalDeriv k φ x • w k else 0) + e.directionalDeriv j φ x • w i := by
  have hl : ∀ k, (e.conformalRescale φ).connectionCoeff i j k x = φ x * e.connectionCoeff i j k x + (if i = j then e.directionalDeriv k φ x else 0) -
      if i = k then e.directionalDeriv j φ x else 0 := fun k => ((Fact.out : MetricConformalChange).connectionCoeff_conformalRescale he hφ hpos x hx i j k).2
  rw [Connection.cotangentTensor_apply, Connection.cotangentTensor_apply]
  simp only [hl, Pi.smul_apply, smul_apply, add_smul, sub_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    mul_smul, ← Finset.smul_sum, smul_sub]
  by_cases hij : i = j
  · simp only [hij, if_true]; abel
  · simp only [hij, if_false, Finset.sum_const_zero]; abel

theorem antisymmetrize_covariantDeriv_conformalRescale (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace}
    (hx : x ∈ U) (a : RealFourSpace → CotangentTensor W) (ha : DifferentiableAt ℝ a x) :
    antisymmetrize W (covariantDeriv (e.conformalRescale φ) (Connection.cotangentTensor (fun y => φ y • Γ y) (e.conformalRescale φ)) (fun y => φ y • a y) x) =
      φ x ^ 2 • antisymmetrize W (covariantDeriv e (Γ.cotangentTensor e) a x) := by
  have hφx : DifferentiableAt ℝ φ x := he.differentiableAt hφ hx
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [antisymmetrize_apply, covariantDeriv_apply, covariantDerivAlong, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply]
  simp only [directionalDeriv_conformalRescale, Frame.directionalDeriv_smul hφx ha, cotangentTensor_conformalRescale he hφ hpos hx]
  simp only [map_smul, PiLp.smul_apply, PiLp.add_apply, smul_add]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (Ne.symm hij)]; module

theorem divergence_conformalRescale (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace}
    (hx : x ∈ U) (a : RealFourSpace → CotangentTensor W) (ha : DifferentiableAt ℝ a x) :
    divergence (e.conformalRescale φ) (fun y => φ y • Γ y) (fun y => φ y ^ 3 • a y) x = φ x ^ 4 • divergence e Γ a x := by
  have hφx : DifferentiableAt ℝ φ x := he.differentiableAt hφ hx
  have hd3 : ∀ i, e.directionalDeriv i (fun y => φ y ^ 3 • a y) x =
      (3 * φ x ^ 2 * e.directionalDeriv i φ x) • a x + φ x ^ 3 • e.directionalDeriv i a x := by
    intro i; rw [Frame.directionalDeriv_smul (φ := fun y => φ y ^ 3) (hφx.pow 3) ha, directionalDeriv_pow hφx]; norm_num
  simp only [divergence, covariantDeriv_apply, covariantDerivAlong, PiLp.add_apply]
  simp only [directionalDeriv_conformalRescale, hd3,cotangentTensor_conformalRescale he hφ hpos hx, if_true, map_smul, PiLp.smul_apply, PiLp.add_apply,
    Fin.sum_univ_four]
  norm_num
  module

theorem divergence_cotangentTensor_conformalRescale (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace}
    (hx : x ∈ U) (B : RealFourSpace → CotangentTensor (CotangentTensor W)) (hBd : DifferentiableAt ℝ B x)
    (hB : ∀ i j, B x j i = -B x i j) :
    divergence (e.conformalRescale φ) (Connection.cotangentTensor (fun y => φ y • Γ y) (e.conformalRescale φ)) (fun y => φ y ^ 2 • B y) x =
      φ x ^ 3 • divergence e (Γ.cotangentTensor e) B x := by
  have hφx : DifferentiableAt ℝ φ x := he.differentiableAt hφ hx
  have hdiag : ∀ i, B x i i = 0 := fun i => by
    have h := hB i i
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hl : ∀ i k, (e.conformalRescale φ).connectionCoeff i i k x = φ x * e.connectionCoeff i i k x + e.directionalDeriv k φ x -
      if i = k then e.directionalDeriv i φ x else 0 := fun i k => by
    simpa using ((Fact.out : MetricConformalChange).connectionCoeff_conformalRescale he hφ hpos x hx i i k).2
  have hs : ∀ (f : Fin 4 → CotangentTensor W) (l : Fin 4), (∑ i, f i) l = ∑ i, f i l := fun f l =>
    map_sum (piLpProj W l) f Finset.univ
  refine PiLp.ext fun l => ?_
  have hd2 : ∀ i, e.directionalDeriv i (fun y => φ y ^ 2 • B y) x =
      (2 * φ x * e.directionalDeriv i φ x) • B x + φ x ^ 2 • e.directionalDeriv i B x := by
    intro i; rw [Frame.directionalDeriv_smul (φ := fun y => φ y ^ 2) (hφx.pow 2) hBd, directionalDeriv_pow hφx]; norm_num
  simp only [divergence, covariantDeriv_apply, covariantDerivAlong, PiLp.add_apply, PiLp.smul_apply, hs]
  simp only [directionalDeriv_conformalRescale, hd2,Connection.cotangentTensor_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, hs, hl,
    cotangentTensor_conformalRescale he hφ hpos hx, map_smul, Fin.sum_univ_four]
  fin_cases l <;> simp [hdiag, hB 0 1, hB 0 2, hB 0 3, hB 1 2, hB 1 3, hB 2 3] <;> module

end

end ConformalRescaleEquations
end MonopoleEquations
