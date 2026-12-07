import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

abbrev stdBasisVec (m : Fin 4) : RealFourSpace := EuclideanSpace.single m 1

theorem eq_sum_smul_stdBasisVec (v : RealFourSpace) : v = ∑ m, v m • stdBasisVec m := by
  ext j; simp [Pi.single_apply]

def divergence (X : RealFourSpace → RealFourSpace) (z : RealFourSpace) : ℝ := ∑ m, fderiv ℝ X z (stdBasisVec m) m

theorem fderiv_coord_apply (X : RealFourSpace → RealFourSpace) (y : RealFourSpace) (m : Fin 4) (h : DifferentiableAt ℝ X y) (v : RealFourSpace) :
    fderiv ℝ (fun z => X z m) y v = fderiv ℝ X y v m := by
  have := ((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).hasFDerivAt.comp y h.hasFDerivAt)
  rw [show (fun z => X z m) = (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ) ∘ X from rfl, this.fderiv]
  simp

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_of_continuousOn_of_zero_outside {U C : Set RealFourSpace} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    {h : RealFourSpace → F} (hh : ContinuousOn h U) (h0 : ∀ y ∉ C, h y = 0) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ U
  · exact hh.continuousAt (hU.mem_nhds hy)
  · have hyC : y ∉ C := fun h' => hy (hCU h')
    have : h =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hC.isOpen_compl.mem_nhds hyC] with z hz using h0 z hz
    exact continuousAt_const.congr this.symm

theorem contDiff_of_contDiffOn_of_zero_outside {n : WithTop ℕ∞} {U C : Set RealFourSpace} (hU : IsOpen U) (hC : IsClosed C)
    (hCU : C ⊆ U) {h : RealFourSpace → F} (hh : ContDiffOn ℝ n h U) (h0 : ∀ y ∉ C, h y = 0) :
    ContDiff ℝ n h := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hh.contDiffAt (hU.mem_nhds hy)
  · have hyC : y ∉ C := fun h' => hy (hCU h')
    have : h =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hC.isOpen_compl.mem_nhds hyC] with z hz using h0 z hz
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem fderiv_eq_zero_of_zero_outside {C : Set RealFourSpace} (hC : IsClosed C) {h : RealFourSpace → F} (h0 : ∀ y ∉ C, h y = 0)
    {y : RealFourSpace} (hy : y ∉ C) : fderiv ℝ h y = 0 := by
  have : h =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hC.isOpen_compl.mem_nhds hy] with z hz using h0 z hz
  rw [this.fderiv_eq]; simp

theorem integrable_of_continuousOn_of_zero_outside {U C : Set RealFourSpace} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {h : RealFourSpace → F} (hh : ContinuousOn h U) (h0 : ∀ y ∉ C, h y = 0) : Integrable h :=
  (continuous_of_continuousOn_of_zero_outside hU hC.isClosed hCU hh h0).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hC h0)

theorem divergence_eq_zero_of_zero_outside {C : Set RealFourSpace} (hC : IsClosed C) {X : RealFourSpace → RealFourSpace} (h0 : ∀ y ∉ C, X y = 0)
    {y : RealFourSpace} (hy : y ∉ C) : divergence X y = 0 := by
  simp [divergence, fderiv_eq_zero_of_zero_outside hC h0 hy]

end

theorem integral_fderiv_apply_eq_neg_integral_mul_divergence {U C : Set RealFourSpace} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) {f : RealFourSpace → ℝ}
    (hf : ContDiffOn ℝ 1 f U) {X : RealFourSpace → RealFourSpace} (hX : ContDiff ℝ 1 X) (hX0 : ∀ y ∉ C, X y = 0) :
    ∫ y, fderiv ℝ f y (X y) = - ∫ y, f y * divergence X y := by
  have hfd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hfdiff : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have hXd : ∀ y, DifferentiableAt ℝ X y := fun y => (hX.differentiable one_ne_zero) y
  have hXc : Continuous X := hX.continuous
  have hXdc : Continuous (fderiv ℝ X) := hX.continuous_fderiv one_ne_zero
  have hC' := hC.isClosed
  have hdX0 : ∀ y ∉ C, fderiv ℝ X y = 0 := fun y hy => fderiv_eq_zero_of_zero_outside hC' hX0 hy
  have key : ∀ m : Fin 4, ∫ y, X y m * fderiv ℝ f y (stdBasisVec m) =
      - ∫ y, fderiv ℝ X y (stdBasisVec m) m * f y := by
    intro m
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure RealFourSpace))
      (f := fun z => X z m) (g := f) (v := stdBasisVec m) ?_ ?_ ?_ ?_ ?_
    · rw [h1]; congr 1; apply integral_congr_ae; filter_upwards with y
      rw [fderiv_coord_apply X y m (hXd y)]
    · refine (integrable_of_continuousOn_of_zero_outside (h := fun y => fderiv ℝ X y (stdBasisVec m) m * f y) hU hC hCU ?_ ?_).congr
        (Eventually.of_forall fun y => ?_)
      · exact ((((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).continuous.comp
          (hXdc.clm_apply continuous_const))).continuousOn).mul (hf.continuousOn)
      · intro y hy; simp [hdX0 y hy]
      · simp only; rw [fderiv_coord_apply X y m (hXd y)]
    · refine integrable_of_continuousOn_of_zero_outside hU hC hCU ?_ ?_
      · exact (((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).continuous.comp hXc).continuousOn).mul
          (hfd.clm_apply continuousOn_const)
      · intro y hy; simp [hX0 y hy]
    · refine integrable_of_continuousOn_of_zero_outside hU hC hCU ?_ ?_
      · exact (((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).continuous.comp hXc).continuousOn).mul
          hf.continuousOn
      · intro y hy; simp [hX0 y hy]
    · intro y _; exact ((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).differentiableAt).comp y (hXd y)
    · intro y hy
      apply hfdiff y (hCU _)
      exact closure_minimal (fun z hz => by
        by_contra hzC; exact hz (by simp [hX0 z hzC])) hC' hy
  have hL : ∀ y, fderiv ℝ f y (X y) = ∑ m, X y m * fderiv ℝ f y (stdBasisVec m) := by
    intro y; conv_lhs => rw [eq_sum_smul_stdBasisVec (X y)]
    simp [map_sum, map_smul, smul_eq_mul]
  have hR : ∀ y, f y * divergence X y = ∑ m, fderiv ℝ X y (stdBasisVec m) m * f y := by
    intro y; simp only [divergence, Finset.mul_sum]; congr 1; ext m; ring
  simp_rw [hL, hR]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun m _ => key m
  · intro m _
    refine integrable_of_continuousOn_of_zero_outside hU hC hCU ?_ ?_
    · exact ((((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).continuous.comp
          (hXdc.clm_apply continuous_const))).continuousOn).mul (hf.continuousOn)
    · intro y hy; simp [hdX0 y hy]
  · intro m _
    refine integrable_of_continuousOn_of_zero_outside hU hC hCU ?_ ?_
    · exact (((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).continuous.comp hXc).continuousOn).mul
          (hfd.clm_apply continuousOn_const)
    · intro y hy; simp [hX0 y hy]

section

theorem divergence_add {X Y : RealFourSpace → RealFourSpace} {z : RealFourSpace} (hX : DifferentiableAt ℝ X z)
    (hY : DifferentiableAt ℝ Y z) : divergence (fun y => X y + Y y) z = divergence X z + divergence Y z := by
  simp only [divergence]; rw [fderiv_fun_add hX hY]; simp [Finset.sum_add_distrib]

theorem divergence_sum {ι : Type*} (s : Finset ι) {X : ι → RealFourSpace → RealFourSpace} {z : RealFourSpace}
    (hX : ∀ i ∈ s, DifferentiableAt ℝ (X i) z) :
    divergence (fun y => ∑ i ∈ s, X i y) z = ∑ i ∈ s, divergence (X i) z := by
  simp only [divergence]
  rw [fderiv_fun_sum hX]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  congr 1; ext m
  simp [WithLp.ofLp_sum]

theorem divergence_smul {F : RealFourSpace → ℝ} {V : RealFourSpace → RealFourSpace} {z : RealFourSpace} (hF : DifferentiableAt ℝ F z)
    (hV : DifferentiableAt ℝ V z) :
    divergence (fun y => F y • V y) z = fderiv ℝ F z (V z) + F z * divergence V z := by
  simp only [divergence]
  rw [fderiv_fun_smul hF hV]
  conv_rhs => rw [eq_sum_smul_stdBasisVec (V z)]
  simp [map_sum, Finset.mul_sum, Finset.sum_add_distrib, add_comm, mul_comm]

theorem divergence_smul_const {F : RealFourSpace → ℝ} (v : RealFourSpace) {z : RealFourSpace} (hF : DifferentiableAt ℝ F z) :
    divergence (fun y => F y • v) z = fderiv ℝ F z v := by
  rw [divergence_smul hF (differentiableAt_const v)]
  simp [divergence]

theorem norm_stdBasisVec (m : Fin 4) : ‖stdBasisVec m‖ = 1 := by simp [stdBasisVec]

theorem abs_sum_apply_stdBasisVec_le (A : RealFourSpace →L[ℝ] RealFourSpace) : |∑ m, A (stdBasisVec m) m| ≤ 4 * ‖A‖ := by
  calc |∑ m, A (stdBasisVec m) m| ≤ ∑ m : Fin 4, ‖A‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        calc |A (stdBasisVec m) m| = ‖A (stdBasisVec m) m‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖A (stdBasisVec m)‖ := PiLp.norm_apply_le _ _
          _ ≤ ‖A‖ * ‖stdBasisVec m‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖A‖ := by rw [norm_stdBasisVec, mul_one]
    _ = 4 * ‖A‖ := by simp

theorem abs_divergence_le (X : RealFourSpace → RealFourSpace) (z : RealFourSpace) : |divergence X z| ≤ 4 * ‖fderiv ℝ X z‖ := by
  unfold divergence
  exact abs_sum_apply_stdBasisVec_le (fderiv ℝ X z)

def traceCLM : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] ℝ :=
  ∑ m, (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ RealFourSpace (stdBasisVec m))

theorem divergence_eq_traceCLM_fderiv (X : RealFourSpace → RealFourSpace) : divergence X = fun z => traceCLM (fderiv ℝ X z) := by
  funext z; simp [divergence, traceCLM]

theorem norm_fderiv_divergence_le {X : RealFourSpace → RealFourSpace} {z : RealFourSpace} (h : DifferentiableAt ℝ (fderiv ℝ X) z) :
    ‖fderiv ℝ (divergence X) z‖ ≤ 4 * ‖iteratedFDeriv ℝ 2 X z‖ := by
  have hd : HasFDerivAt (divergence X) (traceCLM.comp (fderiv ℝ (fderiv ℝ X) z)) z := by
    rw [divergence_eq_traceCLM_fderiv]; exact traceCLM.hasFDerivAt.comp z h.hasFDerivAt
  rw [hd.fderiv]
  have htr : ‖traceCLM‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun A => ?_
    have := abs_sum_apply_stdBasisVec_le A
    simpa [traceCLM] using this
  have h2 : ‖fderiv ℝ (fderiv ℝ X) z‖ = ‖iteratedFDeriv ℝ 2 X z‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  calc ‖traceCLM.comp (fderiv ℝ (fderiv ℝ X) z)‖ ≤ ‖traceCLM‖ * ‖fderiv ℝ (fderiv ℝ X) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 4 * ‖iteratedFDeriv ℝ 2 X z‖ := by
        rw [h2]; exact mul_le_mul_of_nonneg_right htr (norm_nonneg _)

end

end MonopoleEquations.EllipsoidMeanDerivative
