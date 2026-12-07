import MonopoleEquations.WeightedAnalysis.ConnectionWeightAnnulusBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.GaugeGroupL2Bounds
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮)
include hD h𝒮

theorem exists_fderiv_bound_by_covariantDeriv [Fact CovariantDerivExplicitForm] [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact TipParallelSectionProperties] : ∃ c0, 0 ≤ c0 ∧
    (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ z ∈ originComplement, z ∈ innerDisk →
      ‖fderiv ℝ g.2.1 z z + (1 / 10 : ℝ) • g.2.1 z‖ ≤ c0 * ‖(𝒮.covariantDeriv t g).1 z‖ + ‖z‖ * ‖g.2.1 z‖) ∧
    (∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ z ∈ outsideUnitDisk,
      ‖fderiv ℝ g.2.1 z 1 - (Real.tanh z.re / 2) • g.2.1 z‖ ≤ c0 * ‖(𝒮.covariantDeriv t g).1 z‖ ∧
      ‖fderiv ℝ g.2.1 z Complex.I - (Real.tanh z.im / 2) • g.2.1 z‖ ≤ c0 * ‖(𝒮.covariantDeriv t g).1 z‖) := by
  obtain ⟨γ, γs, B, -, -, -, -, -, h6, h7, h8, h9, h10, h11⟩ := (Fact.out : CovariantDerivExplicitForm) D hD
  have hL : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ z ∈ originComplement, (‖z‖ < 1 / 2 ∨ 1 < ‖z‖) →
      (𝒮.covariantDeriv t g).1 z = slowWeight z • firstOrderOperator γ (B t) g.2.1 z := by
    intro t g hg z hz hcase
    rw [h𝒮.covariantDerivative_apply t g z hz, scalarPart_eq_one_of_mem_gaugeGroup D hD 𝒮 h𝒮 hg]
    have hw : limitValue g ∈ D.fibreAlgebraLimitSubspace := g.1.snd.2
    have hf : fibreAlgebraFunction g = (fun _ => fibreOne) + ((fun x => diskCutoff x • D.fibreAlgebraAngularTransport (limitValue g) x) + fun x => connectionWeight x • g.2.1 x) := by
      funext x
      simp only [fibreAlgebraFunction, scalarPart_eq_one_of_mem_gaugeGroup D hD 𝒮 h𝒮 hg, one_smul, Pi.add_apply, add_assoc]
    have dP : DifferentiableAt ℝ (fun x => diskCutoff x • D.fibreAlgebraAngularTransport (limitValue g) x) z := by
      have h1 : DifferentiableAt ℝ diskCutoff z := ((Fact.out : ScaleFunctionsProperties).1.differentiable (by simp)) z
      have h2 : DifferentiableAt ℝ (D.fibreAlgebraAngularTransport (limitValue g)) z :=
        ((((Fact.out : TipParallelSectionProperties) D hD).2.1 _ hw).2.2.2.2.1.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
      exact h1.smul h2
    have dQ : DifferentiableAt ℝ (fun x => connectionWeight x • g.2.1 x) z := (differentiableAt_connectionWeight hz).smul (differentiableAt_of_mem_rapidEquivariantSubmodule g.2 hz)
    have l1 := h9 t 1 0 1 (fun _ => fibreOne) ((fun x => diskCutoff x • D.fibreAlgebraAngularTransport (limitValue g) x) + fun x => connectionWeight x • g.2.1 x) z hz
      (differentiableAt_const _) (dP.add dQ)
    have l2 := h9 t 0 0 1 (fun x => diskCutoff x • D.fibreAlgebraAngularTransport (limitValue g) x) (fun x => connectionWeight x • g.2.1 x) z hz dP dQ
    simp only [mul_zero, add_zero, one_smul] at l1 l2
    rw [hf, l1, h10 t z hz, zero_add, l2, ((h11 _ hw).2 t z hz).2 hcase, zero_add]
    exact (h8 t g.2.1 z hz (differentiableAt_of_mem_rapidEquivariantSubmodule g.2 hz)).2
  have hLn : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ z ∈ originComplement, (‖z‖ < 1 / 2 ∨ 1 < ‖z‖) →
      ‖firstOrderOperator γ (B t) g.2.1 z‖ ≤ ‖(𝒮.covariantDeriv t g).1 z‖ := by
    intro t g hg z hz hcase
    rw [hL t g hg z hz hcase, norm_smul, Real.norm_eq_abs]
    have hρ : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
    rw [abs_of_pos (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) hρ
  have c0n : 0 ≤ ‖γs 0‖ + ‖γs 1‖ := by positivity
  refine ⟨‖γs 0‖ + ‖γs 1‖, c0n, ?_, ?_⟩
  · intro t g hg z hz hT
    have hT' : ‖z‖ < 1 / 4 := hT
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hell : lengthScale z = ‖z‖ := (((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).2.2 (by linarith)).1
    have hi := (h8 t g.2.1 z hz (differentiableAt_of_mem_rapidEquivariantSubmodule g.2 hz)).1
    have ht := h6 t z hz hT (g.2.1 z)
    have hR : (z.re / ‖z‖) • γs 0 (firstOrderOperator γ (B t) g.2.1 z) + (z.im / ‖z‖) • γs 1 (firstOrderOperator γ (B t) g.2.1 z) =
        fderiv ℝ g.2.1 z z + (lengthScale z * (z.re / ‖z‖ * partialLogDeriv connectionWeight z 0 + z.im / ‖z‖ * partialLogDeriv connectionWeight z 1)) • g.2.1 z := by
      rw [hi 0, hi 1, ← ht, fderiv_apply_self_eq_re_smul_add_im_smul]
      simp only [coordDirection, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, smul_smul, hell,
        div_mul_cancel₀ _ hr.ne']
      abel
    have key : fderiv ℝ g.2.1 z z + (1 / 10 : ℝ) • g.2.1 z =
        ((z.re / ‖z‖) • γs 0 (firstOrderOperator γ (B t) g.2.1 z) + (z.im / ‖z‖) • γs 1 (firstOrderOperator γ (B t) g.2.1 z)) -
          (lengthScale z * (z.re / ‖z‖ * partialLogDeriv connectionWeight z 0 + z.im / ‖z‖ * partialLogDeriv connectionWeight z 1) - 1 / 10) • g.2.1 z := by
      rw [hR, sub_smul]; abel
    rw [key]
    refine (norm_sub_le _ _).trans ?_
    have hLn' := hLn t g hg z hz (Or.inl (by linarith))
    have c1 : |z.re / ‖z‖| ≤ 1 := by
      rw [abs_div, abs_norm, div_le_one hr]; exact Complex.abs_re_le_norm z
    have c2 : |z.im / ‖z‖| ≤ 1 := by
      rw [abs_div, abs_norm, div_le_one hr]; exact Complex.abs_im_le_norm z
    have d1 : ‖(z.re / ‖z‖) • γs 0 (firstOrderOperator γ (B t) g.2.1 z)‖ ≤ ‖γs 0‖ * ‖firstOrderOperator γ (B t) g.2.1 z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ 1 * ‖γs 0 (firstOrderOperator γ (B t) g.2.1 z)‖ := mul_le_mul_of_nonneg_right c1 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact (γs 0).le_opNorm _
    have d2 : ‖(z.im / ‖z‖) • γs 1 (firstOrderOperator γ (B t) g.2.1 z)‖ ≤ ‖γs 1‖ * ‖firstOrderOperator γ (B t) g.2.1 z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ 1 * ‖γs 1 (firstOrderOperator γ (B t) g.2.1 z)‖ := mul_le_mul_of_nonneg_right c2 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact (γs 1).le_opNorm _
    have b2 : ‖(lengthScale z * (z.re / ‖z‖ * partialLogDeriv connectionWeight z 0 + z.im / ‖z‖ * partialLogDeriv connectionWeight z 1) - 1 / 10) • g.2.1 z‖ ≤
        ‖z‖ * ‖g.2.1 z‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (connectionWeight_eq_of_mem_innerDisk z hz hT) (norm_nonneg _)
    have b3 := norm_add_le ((z.re / ‖z‖) • γs 0 (firstOrderOperator γ (B t) g.2.1 z)) ((z.im / ‖z‖) • γs 1 (firstOrderOperator γ (B t) g.2.1 z))
    have b4 := mul_le_mul_of_nonneg_left hLn' c0n
    nlinarith
  · intro t g hg z hzF
    have hz1 : 1 < ‖z‖ := hzF
    have hz : z ∈ originComplement := by
      show z ≠ 0; intro h; rw [h, norm_zero] at hz1; linarith
    have hell : lengthScale z = 1 := (((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.2 hz1.le).1
    have hi := (h8 t g.2.1 z hz (differentiableAt_of_mem_rapidEquivariantSubmodule g.2 hz)).1
    have hLn' := hLn t g hg z hz (Or.inr hz1)
    have hfd := partialLogDeriv_connectionWeight_of_mem_outsideUnitDisk z hzF
    have e0 : fderiv ℝ g.2.1 z 1 - (Real.tanh z.re / 2) • g.2.1 z = γs 0 (firstOrderOperator γ (B t) g.2.1 z) := by
      rw [hi 0, h7 t z hzF, hfd.1, hell, one_smul]
      simp [coordDirection, sub_eq_add_neg, neg_smul]
    have e1 : fderiv ℝ g.2.1 z Complex.I - (Real.tanh z.im / 2) • g.2.1 z = γs 1 (firstOrderOperator γ (B t) g.2.1 z) := by
      rw [hi 1, h7 t z hzF, hfd.2, hell, one_smul]
      simp [coordDirection, sub_eq_add_neg, neg_smul]
    have n0 := (γs 0).le_opNorm (firstOrderOperator γ (B t) g.2.1 z)
    have n1 := (γs 1).le_opNorm (firstOrderOperator γ (B t) g.2.1 z)
    have m0 := mul_le_mul_of_nonneg_left hLn' (norm_nonneg (γs 0))
    have m1 := mul_le_mul_of_nonneg_left hLn' (norm_nonneg (γs 1))
    have p0 := norm_nonneg (γs 0)
    have p1 := norm_nonneg (γs 1)
    have q := norm_nonneg ((𝒮.covariantDeriv t g).1 z)
    rw [e0, e1]
    constructor <;> nlinarith

end MonopoleEquations.GaugeGroupL2Bounds
