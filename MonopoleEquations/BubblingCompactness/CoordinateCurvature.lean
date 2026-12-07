import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.CurvaturePullback

variable {r s : ℕ}

theorem eq_sum_smul_single (u : RealFourSpace) : u = ∑ m, u m • EuclideanSpace.single m (1 : ℝ) := by
  ext k; simp [Pi.single_apply]

theorem apply_inverse_apply_of_isInvertible (L : RealFourSpace →L[ℝ] RealFourSpace) (h : L.IsInvertible) (u : RealFourSpace) : L (L.inverse u) = u := by
  obtain ⟨M, rfl⟩ := h
  simp

theorem inverse_apply_self_of_isInvertible (L : RealFourSpace →L[ℝ] RealFourSpace) (h : L.IsInvertible) (u : RealFourSpace) :
    L.inverse (L u) = u := by
  obtain ⟨M, rfl⟩ := h
  simp

def coordCurvature (b : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) (v w : RealFourSpace) : InfinitesimalGaugeAlgebra r s :=
  fderiv ℝ b x v w - fderiv ℝ b x w v + InfinitesimalGaugeAlgebra.bracket (b x v) (b x w)

def coordCurvatureCLM (b : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  fderiv ℝ b x - (fderiv ℝ b x).flip + InfinitesimalGaugeAlgebra.bracket.bilinearComp (b x) (b x)

theorem coordCurvatureCLM_apply (b : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)) (x v w : RealFourSpace) : coordCurvatureCLM b x v w = coordCurvature b x v w := by
  simp [coordCurvatureCLM, coordCurvature]

theorem coordCurvature_sum_sum (b : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) (a c : Fin 4 → ℝ) (u w : Fin 4 → RealFourSpace) :
    coordCurvature b x (∑ m, a m • u m) (∑ n, c n • w n) = ∑ m, ∑ n, (a m * c n) • coordCurvature b x (u m) (w n) := by
  rw [← coordCurvatureCLM_apply]
  simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
    coordCurvatureCLM_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by rw [mul_comm]

theorem differentiableAt_basisVector (e : Frame) (x : RealFourSpace) (he : DifferentiableAt ℝ e x) (k : Fin 4) :
    DifferentiableAt ℝ (e.basisVector k) x := by
  unfold Frame.basisVector; exact he.clm_apply (differentiableAt_const _)

theorem fieldStrength_eq_coordCurvature (e : Frame) (A : GaugePotential r s) (b : RealFourSpace → (RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace)
    (he : DifferentiableAt ℝ e x) (hinv : (e x).IsInvertible) (hb : DifferentiableAt ℝ b x)
    (hA : ∀ᶠ y in 𝓝 x, ∀ i, A y i = b y (e.basisVector i y)) (i j : Fin 4) :
    fieldStrength e A x i j = coordCurvature b x (e.basisVector i x) (e.basisVector j x) := by
  have hd : ∀ k l, e.directionalDeriv k (fun y => A y l) x =
      b x (fderiv ℝ (e.basisVector l) x (e.basisVector k x)) + fderiv ℝ b x (e.basisVector k x) (e.basisVector l x) := by
    intro k l
    have h1 : (fun y => A y l) =ᶠ[𝓝 x] fun y => b y (e.basisVector l y) := hA.mono fun y hy => hy l
    simp only [Frame.directionalDeriv, h1.fderiv_eq, fderiv_clm_apply hb (differentiableAt_basisVector e x he l)]
    simp
  have hAx : ∀ k, A x k = b x (e.basisVector k x) := fun k => hA.self_of_nhds k
  have hc : ∑ k, e.structureCoeff i j k x • A x k = b x (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x) := by
    simp only [hAx, Frame.structureCoeff, ← map_smul, ← map_sum]
    congr 1
    set L := VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x
    have : ∑ k, (e.coframe x L) k • e.basisVector k x = e x (e.coframe x L) := by
      conv_rhs => rw [eq_sum_smul_single (e.coframe x L)]
      simp [Frame.basisVector, map_sum, map_smul]
    rw [this]; exact apply_inverse_apply_of_isInvertible _ hinv L
  simp only [fieldStrength, PiLp.toLp_apply, hd, hc]
  simp only [hAx, coordCurvature, VectorField.lieBracket, map_sub]
  abel

def coordOneForm (e : Frame) (A : GaugePotential r s) (y : RealFourSpace) : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ m : Fin 4, ((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).comp (e.coframe y)).smulRight (A y m)

theorem coordOneForm_apply (e : Frame) (A : GaugePotential r s) (y v : RealFourSpace) :
    coordOneForm e A y v = ∑ m, (e.coframe y v) m • A y m := by
  simp [coordOneForm]

theorem coordOneForm_basisVector (e : Frame) (A : GaugePotential r s) (y : RealFourSpace) (hinv : (e y).IsInvertible) (i : Fin 4) :
    coordOneForm e A y (e.basisVector i y) = A y i := by
  rw [coordOneForm_apply]
  simp only [Frame.coframe, Frame.basisVector, inverse_apply_self_of_isInvertible _ hinv]
  simp [Pi.single_apply]

theorem coframe_contDiffOn (e : Frame) (U : Set RealFourSpace) (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := by
  intro y hy
  obtain ⟨M, hM⟩ := he.isInvertible y hy
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e y) := hM ▸ contDiffAt_map_inverse M
  exact h1.comp_contDiffWithinAt y (he.contDiffOn y hy)

theorem coordOneForm_contDiffOn (e : Frame) (A : GaugePotential r s) (U : Set RealFourSpace) (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordOneForm e A) U := by
  have hco := coframe_contDiffOn e U he
  unfold coordOneForm
  refine ContDiffOn.sum fun m _ => ?_
  have h1 : ContDiffOn ℝ ∞ (fun y => (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).comp (e.coframe y)) U :=
    contDiffOn_const.clm_comp hco
  have h2 : ContDiffOn ℝ ∞ (fun y => A y m) U :=
    (contDiffOn_piLp 2).1 hA m
  exact (ContinuousLinearMap.smulRightL ℝ RealFourSpace (InfinitesimalGaugeAlgebra r s)).contDiff.comp_contDiffOn h1 |>.clm_apply h2

end MonopoleEquations.CurvaturePullback
