import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace MetricPathCurvatureBounds

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace}

theorem top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast le_of_eq (top_add (1 : ℕ∞))

theorem contDiffOn_prod_fderiv_snd (hU : IsOpen U) {F : ℝ × RealFourSpace → A} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => F (z.1, y)) z.2) (univ ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  have hS : univ ×ˢ U ∈ 𝓝 (t, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have hF : ContDiffAt ℝ ∞ F (t, x) := h.contDiffAt hS
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.fderiv (f := fun (z : ℝ × RealFourSpace) y => F (z.1, y)) (g := Prod.snd) ?_ contDiffAt_snd
    top_add_one_le_top
  have hg : ContDiff ℝ ∞ (fun p : (ℝ × RealFourSpace) × RealFourSpace => (p.1.1, p.2)) := by fun_prop
  exact hF.comp (x := ((t, x), x)) hg.contDiffAt

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨M, rfl⟩ := h
  exact M.toLinearEquiv.isUnit_det'.ne_zero

variable {e : ℝ → Frame} (hU : IsOpen U) (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
  (hinv : ∀ t, ∀ x ∈ U, (e t x).IsInvertible)
include he

theorem contDiffOn_prod_basisVector (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).basisVector i z.2) (univ ×ˢ U) :=
  he.clm_apply contDiffOn_const

include hU in
theorem contDiffOn_prod_directionalDeriv {F : ℝ × RealFourSpace → A} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).directionalDeriv i (fun y => F (z.1, y)) z.2) (univ ×ˢ U) :=
  (contDiffOn_prod_fderiv_snd hU h).clm_apply (contDiffOn_prod_basisVector he i)

include hU hinv in
theorem contDiffOn_prod_coframe : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).coframe z.2) (univ ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  obtain ⟨M, hM⟩ := hinv t x hx
  have hS : univ ×ˢ U ∈ 𝓝 (t, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e t x) := hM ▸ contDiffAt_map_inverse M
  exact (h1.comp (t, x) (he.contDiffAt hS)).contDiffWithinAt

include hU hinv in
theorem contDiffOn_prod_structureCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).structureCoeff i j k z.2) (univ ×ˢ U) := by
  have hb : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
      VectorField.lieBracket ℝ ((e z.1).basisVector i) ((e z.1).basisVector j) z.2) (univ ×ˢ U) :=
    ((contDiffOn_prod_fderiv_snd hU (contDiffOn_prod_basisVector he j)).clm_apply (contDiffOn_prod_basisVector he i)).sub
      ((contDiffOn_prod_fderiv_snd hU (contDiffOn_prod_basisVector he i)).clm_apply (contDiffOn_prod_basisVector he j))
  exact ((contDiffOn_piLp 2).mp ((contDiffOn_prod_coframe hU he hinv).clm_apply hb)) k

include hU hinv in
theorem contDiffOn_prod_connectionCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).connectionCoeff i j k z.2) (univ ×ˢ U) :=
  (((contDiffOn_prod_structureCoeff hU he hinv i j k).sub (contDiffOn_prod_structureCoeff hU he hinv i k j)).sub (contDiffOn_prod_structureCoeff hU he hinv j k i)).div_const 2

include hU hinv in
theorem contDiffOn_prod_torsionFreeMetricConnection (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).torsionFreeMetricConnection z.2 i) (univ ×ˢ U) := by
  refine contDiffOn_clm_apply.mpr fun v => (contDiffOn_piLp 2).mpr fun j => ?_
  have : ∀ z : ℝ × RealFourSpace, (e z.1).torsionFreeMetricConnection z.2 i v j = -∑ k, (e z.1).connectionCoeff i j k z.2 * v k := by
    intro z
    simp [Frame.torsionFreeMetricConnection, Connection.cotangentTensor, piLpCLM_apply, piLpProj_apply]
  simp_rw [this]
  exact (ContDiffOn.sum fun k _ => (contDiffOn_prod_connectionCoeff hU he hinv i j k).mul contDiffOn_const).neg

include hU hinv in
theorem contDiffOn_prod_curvature (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => curvature (e z.1) (e z.1).torsionFreeMetricConnection z.2 i j) (univ ×ˢ U) := by
  unfold curvature
  exact (((contDiffOn_prod_directionalDeriv hU he (contDiffOn_prod_torsionFreeMetricConnection hU he hinv j) i).sub (contDiffOn_prod_directionalDeriv hU he (contDiffOn_prod_torsionFreeMetricConnection hU he hinv i) j)).add
    (((contDiffOn_prod_torsionFreeMetricConnection hU he hinv i).mul (contDiffOn_prod_torsionFreeMetricConnection hU he hinv j)).sub ((contDiffOn_prod_torsionFreeMetricConnection hU he hinv j).mul (contDiffOn_prod_torsionFreeMetricConnection hU he hinv i)))).sub
    (ContDiffOn.sum fun k _ => (contDiffOn_prod_structureCoeff hU he hinv i j k).smul (contDiffOn_prod_torsionFreeMetricConnection hU he hinv k))

include hU hinv in
theorem contDiffOn_prod_curvatureTensor (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).curvatureTensor z.2 i j k l) (univ ×ˢ U) :=
  (contDiffOn_piLp 2).mp ((contDiffOn_prod_curvature hU he hinv i j).clm_apply contDiffOn_const) l

include hU hinv in
theorem contDiffOn_prod_curvatureAsTensor : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).curvatureAsTensor z.2) (univ ×ˢ U) :=
  (contDiffOn_piLp 2).mpr fun i => (contDiffOn_piLp 2).mpr fun j => (contDiffOn_piLp 2).mpr fun k =>
    (contDiffOn_piLp 2).mpr fun l => contDiffOn_prod_curvatureTensor hU he hinv i j k l

theorem continuousOn_prod_abs_det : ContinuousOn (fun z : ℝ × RealFourSpace => |(e z.1 z.2).det|) (univ ×ˢ U) :=
  (ContinuousLinearMap.continuous_det.comp_continuousOn he.continuousOn).abs

include hinv in
theorem continuousOn_prod_volumeDensity : ContinuousOn (fun z : ℝ × RealFourSpace => (e z.1).volumeDensity z.2) (univ ×ˢ U) := by
  have hd : ContinuousOn (fun z : ℝ × RealFourSpace => (e z.1 z.2).det) (univ ×ˢ U) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.continuousOn
  exact (hd.abs).inv₀ fun z hz => abs_ne_zero.mpr (det_ne_zero_of_isInvertible (hinv z.1 z.2 hz.2))

end MetricPathCurvatureBounds
end MonopoleEquations
