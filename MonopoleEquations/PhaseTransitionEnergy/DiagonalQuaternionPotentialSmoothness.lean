import MonopoleEquations.PhaseTransitionEnergy.DiagonalQuaternionPotential
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace DiagonalQuaternionPotential

theorem inner_fderiv_eq_zero_of_eventually_inner_eq_zero {P : RealFourSpace → ℍ} {x : RealFourSpace} (hP : DifferentiableAt ℝ P x) (c : ℍ)
    (h : ∀ᶠ y in 𝓝 x, ⟪c, P y⟫ = 0) (v : RealFourSpace) : ⟪c, fderiv ℝ P x v⟫ = 0 := by
  have h1 : HasFDerivAt (fun y => innerSL ℝ c (P y)) ((innerSL ℝ c).comp (fderiv ℝ P x)) x :=
    (innerSL ℝ c).hasFDerivAt.comp x hP.hasFDerivAt
  have h2 : HasFDerivAt (fun y => innerSL ℝ c (P y)) (0 : RealFourSpace →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (h.mono fun y hy => by simpa using hy)
  have := congrArg (fun T : RealFourSpace →L[ℝ] ℝ => T v) (h1.unique h2)
  simpa using this

theorem fderiv_mul_star_imJ_imK_eq_zero {P : RealFourSpace → ℍ} {x : RealFourSpace} (hP : DifferentiableAt ℝ P x)
    (hN : ∀ᶠ y in 𝓝 x, NormalizesImagI (P y)) (hp : ‖P x‖ = 1) (v : RealFourSpace) :
    (fderiv ℝ P x v * star (P x)).imJ = 0 ∧ (fderiv ℝ P x v * star (P x)).imK = 0 := by
  have hs : (P x).re ^ 2 + (P x).imI ^ 2 + (P x).imJ ^ 2 + (P x).imK ^ 2 = 1 := by
    rw [← quaternion_norm_sq_eq_coords, hp]; norm_num
  have hc : ContinuousAt P x := hP.continuousAt
  have key : ∀ c : ℍ, (∀ᶠ y in 𝓝 x, ⟪c, P y⟫ = 0) → ⟪c, fderiv ℝ P x v⟫ = 0 :=
    fun c h => inner_fderiv_eq_zero_of_eventually_inner_eq_zero hP c h v
  rcases hN.self_of_nhds with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hev : ∀ᶠ y in 𝓝 x, (P y).imJ = 0 ∧ (P y).imK = 0 := by
      have hcont : ContinuousAt (fun y => (P y).re ^ 2 + (P y).imI ^ 2) x :=
        ((Quaternion.continuous_re.continuousAt.comp hc).pow 2).add
          ((Quaternion.continuous_imI.continuousAt.comp hc).pow 2)
      have h0 : (P x).re ^ 2 + (P x).imI ^ 2 = 1 := by rw [h1, h2] at hs; linarith
      have hg : ∀ᶠ y in 𝓝 x, (1 / 2 : ℝ) < (P y).re ^ 2 + (P y).imI ^ 2 :=
        hcont.eventually (lt_mem_nhds (by beta_reduce; linarith))
      filter_upwards [hN, hg] with y hy hgy
      rcases hy with h | ⟨h3, h4⟩
      · exact h
      · rw [h3, h4] at hgy; norm_num at hgy
    have dJ := key (imaginaryUnits 1) (hev.mono fun y hy => by simp [quaternion_inner_eq_coords, imaginaryUnits, hy.1])
    have dK := key (imaginaryUnits 2) (hev.mono fun y hy => by simp [quaternion_inner_eq_coords, imaginaryUnits, hy.2])
    simp [quaternion_inner_eq_coords, imaginaryUnits] at dJ dK
    constructor <;> simp [Quaternion.imJ_mul, Quaternion.imK_mul, dJ, dK, h1, h2]
  · have hev : ∀ᶠ y in 𝓝 x, (P y).re = 0 ∧ (P y).imI = 0 := by
      have hcont : ContinuousAt (fun y => (P y).imJ ^ 2 + (P y).imK ^ 2) x :=
        ((Quaternion.continuous_imJ.continuousAt.comp hc).pow 2).add
          ((Quaternion.continuous_imK.continuousAt.comp hc).pow 2)
      have h0 : (P x).imJ ^ 2 + (P x).imK ^ 2 = 1 := by rw [h1, h2] at hs; linarith
      have hg : ∀ᶠ y in 𝓝 x, (1 / 2 : ℝ) < (P y).imJ ^ 2 + (P y).imK ^ 2 :=
        hcont.eventually (lt_mem_nhds (by beta_reduce; linarith))
      filter_upwards [hN, hg] with y hy hgy
      rcases hy with ⟨h3, h4⟩ | h
      · rw [h3, h4] at hgy; norm_num at hgy
      · exact h
    have dR := key (quaternionBasis 0) (hev.mono fun y hy => by simp [quaternion_inner_eq_coords, quaternionBasis, hy.1])
    have dI := key (imaginaryUnits 0) (hev.mono fun y hy => by simp [quaternion_inner_eq_coords, imaginaryUnits, hy.2])
    simp [quaternion_inner_eq_coords, imaginaryUnits, quaternionBasis] at dR dI
    constructor <;> simp [Quaternion.imJ_mul, Quaternion.imK_mul, dR, dI, h1, h2]

theorem directionalDeriv_diagonal_pair (e : Frame) (i : Fin 4) {P : RealFourSpace → ℍ} {x : RealFourSpace} (hP : DifferentiableAt ℝ P x) :
    e.directionalDeriv i (fun y => (((![P y, P y] : Fin 2 → ℍ), (1 : Fin 2 → ℂ)) : GaugeAmbientAlgebra 2 2)) x =
      ((![e.directionalDeriv i P x, e.directionalDeriv i P x] : Fin 2 → ℍ), (0 : Fin 2 → ℂ)) := by
  have h1 : HasFDerivAt (fun y => (![P y, P y] : Fin 2 → ℍ))
      (ContinuousLinearMap.pi fun _ : Fin 2 => fderiv ℝ P x) x := by
    refine hasFDerivAt_pi.2 fun c => ?_
    fin_cases c <;> simpa using hP.hasFDerivAt
  have h2 := h1.prodMk (hasFDerivAt_const (1 : Fin 2 → ℂ) x)
  unfold Frame.directionalDeriv
  rw [h2.fderiv]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · fin_cases c <;> rfl
  · simp

theorem norm_fst_eq_one_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : ‖k.1‖ = 1 := by
  have h := congrArg Prod.fst (Unitary.star_mul_self_of_mem hk)
  exact (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm k.1).1 (by simpa using h)

theorem imI_eq_inner_imaginaryUnits (z : ℍ) : z.imI = ⟪imaginaryUnits 0, z⟫ := by simp [quaternion_inner_eq_coords, imaginaryUnits]

theorem contDiffOn_scaledComplexGradient {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (c : ℝ) (he : e.IsSmoothOn U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.scaledComplexGradient c f) U :=
  ((-c) • leftRightMulCLM (imaginaryUnits 0) 1).contDiff.comp_contDiffOn (contDiffOn_covariantDeriv he contDiffOn_const hf)

theorem contDiffOn_selfDualConnectionPotential_add_smul {e : Frame} {U : Set RealFourSpace} {ζ f : RealFourSpace → ℝ} (he : e.IsSmoothOn U)
    (hζ : ContDiffOn ℝ ∞ ζ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionPotential y + ζ y • e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) y) U := by
  have hθ := contDiffOn_scaledComplexGradient (1 / 4) he hf
  have hsp : ∀ j, ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionForm y j) U := fun j => contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm j
  have hθj : ∀ j, ContDiffOn ℝ ∞ (fun y => e.scaledComplexGradient (1 / 4) f y j) U := fun j =>
    (piLpProj ℝ j).contDiff.comp_contDiffOn hθ
  have hI : ∀ j, ContDiffOn ℝ ∞ (fun y => (e.selfDualConnectionForm y j).imI) U := fun j => by
    simp only [imI_eq_inner_imaginaryUnits]; exact contDiffOn_const.inner ℝ (hsp j)
  have hk : ∀ j, ContDiffOn ℝ ∞ (fun y => e.connectionFormJKPart y j) U := fun j => by
    simp only [connectionFormJKPart_apply]; exact (hsp j).sub ((hI j).smul contDiffOn_const)
  simp only [selfDualConnectionPotential_add_smul_reducedPotentialDifference]
  exact contDiffOn_toLp fun j => diagonalQuaternionInclusion.contDiff.comp_contDiffOn
    ((hsp j).add (hζ.smul (((hθj j).smul contDiffOn_const).sub (hk j))))

theorem sum_smul_add_smul (c : Fin 4 → ℝ) (z w : Fin 4 → ℍ) (ζ : ℝ) :
    ∑ j, c j • (z j + ζ • w j) = ∑ j, c j • z j + ζ • ∑ j, c j • w j := by
  simp only [Fin.sum_univ_four, smul_add, smul_comm (c _) ζ]; module

end DiagonalQuaternionPotential
end MonopoleEquations
