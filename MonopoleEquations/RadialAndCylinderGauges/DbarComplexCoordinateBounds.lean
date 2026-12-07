import MonopoleEquations.RadialAndCylinderGauges.IteratedPartialDerivatives
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dbar_eq (J : E →L[ℝ] E) (g : ℂ → E) : dbar J g = fun y => partialDeriv 1 g y - J (partialDeriv Complex.I g y) := rfl

theorem contDiffOn_dbar {U : Set ℂ} (hU : IsOpen U) (J : E →L[ℝ] E) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (dbar J g) U := by
  rw [dbar_eq]
  exact (contDiffOn_partialDeriv hU 1 hg).sub (J.contDiff.comp_contDiffOn (contDiffOn_partialDeriv hU _ hg))

theorem partialDeriv_partialDeriv_eq_iteratedFDeriv_two {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U) (v w : ℂ) {z : ℂ}
    (hz : z ∈ U) : partialDeriv v (partialDeriv w g) z = iteratedFDeriv ℝ 2 g z ![v, w] := by
  have := iteratedPartialDeriv_eq_iteratedFDeriv hU hg 2 ![v, w] z hz
  rw [← this]
  rfl

theorem dbar_partialDeriv_eq_partialDeriv_dbar {U : Set ℂ} (hU : IsOpen U) (J : E →L[ℝ] E) {g : ℂ → E} (hg : ContDiffOn ℝ ∞ g U)
    (w : ℂ) {z : ℂ} (hz : z ∈ U) : dbar J (partialDeriv w g) z = partialDeriv w (dbar J g) z := by
  have hsym : IsSymmSndFDerivAt ℝ g z :=
    (hg.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp; norm_cast)
  have d1 : DifferentiableAt ℝ (partialDeriv 1 g) z :=
    ((contDiffOn_partialDeriv hU 1 hg).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (partialDeriv Complex.I g) z :=
    ((contDiffOn_partialDeriv hU Complex.I hg).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hd : HasFDerivAt (fun y => partialDeriv 1 g y - J (partialDeriv Complex.I g y))
      (fderiv ℝ (partialDeriv 1 g) z - J.comp (fderiv ℝ (partialDeriv Complex.I g) z)) z :=
    d1.hasFDerivAt.sub (J.hasFDerivAt.comp z d2.hasFDerivAt)
  rw [dbar_eq, dbar_eq]
  show partialDeriv 1 (partialDeriv w g) z - J (partialDeriv Complex.I (partialDeriv w g) z) = fderiv ℝ (fun y => partialDeriv 1 g y - J (partialDeriv Complex.I g y)) z w
  rw [hd.fderiv]
  change partialDeriv 1 (partialDeriv w g) z - J (partialDeriv Complex.I (partialDeriv w g) z) = partialDeriv w (partialDeriv 1 g) z - J (partialDeriv w (partialDeriv Complex.I g) z)
  rw [partialDeriv_partialDeriv_eq_iteratedFDeriv_two hU hg _ _ hz, partialDeriv_partialDeriv_eq_iteratedFDeriv_two hU hg _ _ hz, partialDeriv_partialDeriv_eq_iteratedFDeriv_two hU hg _ _ hz, partialDeriv_partialDeriv_eq_iteratedFDeriv_two hU hg _ _ hz, hsym.iteratedFDeriv_cons,
    hsym.iteratedFDeriv_cons (v := Complex.I)]

theorem eqOn_dbar_iteratedPartialDeriv {U : Set ℂ} (hU : IsOpen U) (J : E →L[ℝ] E) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (n : ℕ) (τ : Fin n → ℂ), EqOn (dbar J (iteratedPartialDeriv n τ f)) (iteratedPartialDeriv n τ (dbar J f)) U
  | 0, _ => fun _ _ => rfl
  | n + 1, τ => by
    intro z hz
    show dbar J (partialDeriv (τ 0) (iteratedPartialDeriv n (Fin.tail τ) f)) z = partialDeriv (τ 0) (iteratedPartialDeriv n (Fin.tail τ) (dbar J f)) z
    rw [dbar_partialDeriv_eq_partialDeriv_dbar hU J (contDiffOn_iteratedPartialDeriv hU hf n _) _ hz]
    exact eqOn_partialDeriv_of_eqOn hU _ (eqOn_dbar_iteratedPartialDeriv hU J hf n (Fin.tail τ)) hz

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def complexBasisVec (b : Bool) : ℂ := if b then Complex.I else 1

theorem norm_complexBasisVec (b : Bool) : ‖complexBasisVec b‖ = 1 := by cases b <;> simp [complexBasisVec]

def complexCoord (z : ℂ) (b : Bool) : ℝ := if b then z.im else z.re

theorem abs_complexCoord_le_norm (z : ℂ) (b : Bool) : |complexCoord z b| ≤ ‖z‖ := by
  cases b
  · simpa [complexCoord] using Complex.abs_re_le_norm z
  · simpa [complexCoord] using Complex.abs_im_le_norm z

theorem sum_complexCoord_smul_complexBasisVec (z : ℂ) : ∑ b : Bool, complexCoord z b • complexBasisVec b = z := by
  rw [Fintype.sum_bool]
  apply Complex.ext <;> simp [complexCoord, complexBasisVec]

theorem norm_le_sum_norm_apply_complexBasisVec {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) F) :
    ‖m‖ ≤ ∑ τ : Fin n → Bool, ‖m (fun k => complexBasisVec (τ k))‖ := by
  apply m.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  have hv : m v = m (fun i => ∑ b : Bool, complexCoord (v i) b • complexBasisVec b) := by
    congr 1; funext i; exact (sum_complexCoord_smul_complexBasisVec (v i)).symm
  rw [hv, m.map_sum]
  simp_rw [m.map_smul_univ]
  calc ‖∑ r : Fin n → Bool, (∏ i, complexCoord (v i) (r i)) • m (fun i => complexBasisVec (r i))‖
      ≤ ∑ r : Fin n → Bool, ‖(∏ i, complexCoord (v i) (r i)) • m (fun i => complexBasisVec (r i))‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin n → Bool, (∏ i, ‖v i‖) * ‖m (fun i => complexBasisVec (r i))‖ := by
        gcongr with r
        rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
        gcongr with i
        exact abs_complexCoord_le_norm _ _
    _ = (∑ τ : Fin n → Bool, ‖m (fun k => complexBasisVec (τ k))‖) * ∏ i, ‖v i‖ := by
        rw [Finset.sum_mul]; congr 1; funext r; ring

theorem norm_apply_complexBasisVec_le_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) F) (τ : Fin n → Bool) :
    ‖m (fun k => complexBasisVec (τ k))‖ ≤ ‖m‖ := by
  have := m.le_opNorm (fun k => complexBasisVec (τ k))
  simpa [norm_complexBasisVec] using this

theorem iteratedFDerivNorm_le_sum_norm_iteratedPartialDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {z : ℂ}
    (hz : z ∈ U) : iteratedFDerivNorm n f z ≤ ∑ τ : Fin n → Bool, ‖iteratedPartialDeriv n (fun k => complexBasisVec (τ k)) f z‖ := by
  simp only [iteratedPartialDeriv_eq_iteratedFDeriv hU hf n _ z hz]
  exact norm_le_sum_norm_apply_complexBasisVec _

theorem norm_iteratedPartialDeriv_le_iteratedFDerivNorm {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ)
    (τ : Fin n → Bool) {z : ℂ} (hz : z ∈ U) : ‖iteratedPartialDeriv n (fun k => complexBasisVec (τ k)) f z‖ ≤ iteratedFDerivNorm n f z := by
  rw [iteratedPartialDeriv_eq_iteratedFDeriv hU hf n _ z hz]
  exact norm_apply_complexBasisVec_le_norm _ _

theorem iteratedFDerivNorm_succ_le_sum_iteratedFDerivNorm_one {U : Set ℂ} (hU : IsOpen U) {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {z : ℂ}
    (hz : z ∈ U) : iteratedFDerivNorm (n + 1) f z ≤
      ∑ τ : Fin (n + 1) → Bool, iteratedFDerivNorm 1 (iteratedPartialDeriv n (fun k => complexBasisVec (Fin.tail τ k)) f) z := by
  refine (iteratedFDerivNorm_le_sum_norm_iteratedPartialDeriv hU hf (n + 1) hz).trans (Finset.sum_le_sum (fun τ _ => ?_))
  show ‖fderiv ℝ (iteratedPartialDeriv n (Fin.tail fun k => complexBasisVec (τ k)) f) z (complexBasisVec (τ 0))‖ ≤ _
  rw [iteratedFDerivNorm, norm_iteratedFDeriv_one]
  have := (fderiv ℝ (iteratedPartialDeriv n (Fin.tail fun k => complexBasisVec (τ k)) f) z).le_opNorm (complexBasisVec (τ 0))
  rw [norm_complexBasisVec, mul_one] at this
  exact this

end
end NonlinearDbarRegularity
end MonopoleEquations
