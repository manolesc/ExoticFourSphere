import MonopoleEquations.BubblingCompactness.FieldStrengthSelfDualDecomposition
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyAtomQuantization

variable {r s : ℕ}

theorem continuousOn_coframe {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) : ContinuousOn e.coframe W := by
  intro x hx
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  have h1 : ContinuousAt e x := (he.contDiffOn.continuousOn.continuousAt (he.isOpen.mem_nhds hx))
  have h2 : ContinuousAt ContinuousLinearMap.inverse (e x) := by
    rw [← hL]; exact (contDiffAt_map_inverse (n := 0) L).continuousAt
  exact (h2.comp h1).continuousWithinAt

theorem contDiffOn_basisVector {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) W :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem continuousOn_directionalDeriv {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : RealFourSpace → F} (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContinuousOn (e.directionalDeriv i f) W :=
  (hf.continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i).continuousOn

theorem continuousOn_structureCoeff {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i j k : Fin 4) :
    ContinuousOn (e.structureCoeff i j k) W := by
  have hl : ContinuousOn (fun y => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) y) W := by
    simp only [VectorField.lieBracket]
    exact (continuousOn_directionalDeriv he (contDiffOn_basisVector he j) i).sub (continuousOn_directionalDeriv he (contDiffOn_basisVector he i) j)
  exact (continuous_apply k).comp_continuousOn
    ((PiLp.continuous_ofLp 2 _).comp_continuousOn ((continuousOn_coframe he).clm_apply hl))

theorem continuousOn_fieldStrength_apply {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) (m n : Fin 4) : ContinuousOn (fun y => fieldStrength e A y m n) W := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) W := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have cj : ∀ j, ContinuousOn (fun z => A z j) W := fun j => (comp j).continuousOn
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (A y m) (A y n)) W :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have hs : ContinuousOn (fun y => ∑ k, e.structureCoeff m n k y • A y k) W :=
    continuousOn_finsetSum _ fun k _ => (continuousOn_structureCoeff he m n k).smul (cj k)
  exact (((continuousOn_directionalDeriv he (comp n) m).sub (continuousOn_directionalDeriv he (comp m) n)).add hbr).sub hs

theorem continuousOn_fieldStrength {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fieldStrength e A) W := by
  have : ∀ m, ContinuousOn (fun y => fieldStrength e A y m) W := fun m =>
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun n => continuousOn_fieldStrength_apply he hA m n)
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 this)

theorem continuous_factorNormSq (f : GaugeFactor r s) : Continuous (factorNormSq f : SelfDualTensor (InfinitesimalGaugeAlgebra r s) → ℝ) := by
  unfold factorNormSq factorInner
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun α _ => ?_
  have h : Continuous fun w : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => w a α :=
    ((piLpProj ℝ α).comp (piLpProj (InfinitesimalGaugeAlgebra r s) a)).continuous
  split_ifs
  · exact h.mul h
  · exact continuous_const

theorem continuousOn_factorNormSq_selfDualFieldStrength (f : GaugeFactor r s) {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fun y => factorNormSq f (selfDualFieldStrength e A y)) W :=
  (continuous_factorNormSq f).comp_continuousOn ((selfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (continuousOn_fieldStrength he hA))

theorem continuousOn_factorNormSq_antiSelfDualFieldStrength (f : GaugeFactor r s) {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fun y => factorNormSq f (antiSelfDualFieldStrength e A y)) W :=
  (continuous_factorNormSq f).comp_continuousOn ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (continuousOn_fieldStrength he hA))

theorem det_ne_zero_of_isSmoothOn {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {x : RealFourSpace} (hx : x ∈ W) :
    (e x).det ≠ 0 := by
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  rw [← hL]
  exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero

theorem det_coframe_eq_inv_det {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {x : RealFourSpace} (hx : x ∈ W) :
    (e.coframe x).det = ((e x).det)⁻¹ := by
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  unfold Frame.coframe
  rw [← hL, ContinuousLinearMap.inverse_equiv]
  exact LinearEquiv.det_coe_symm L.toLinearEquiv

theorem continuousOn_volumeDensity {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) : ContinuousOn e.volumeDensity W :=
  ((ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn).abs).inv₀
    fun x hx => abs_ne_zero.2 (det_ne_zero_of_isSmoothOn he hx)

theorem volumeDensity_pos {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {x : RealFourSpace} (hx : x ∈ W) :
    0 < e.volumeDensity x := inv_pos.2 (abs_pos.2 (det_ne_zero_of_isSmoothOn he hx))

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := inv_nonneg.2 (abs_nonneg _)

theorem exists_sign_volumeDensity_eq_mul_det_coframe {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (hc : IsPreconnected W) {z : RealFourSpace}
    (hz : z ∈ W) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ W, e.volumeDensity x = σ * (e.coframe x).det := by
  have hcont : ContinuousOn (fun x => (e x).det) W :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn
  rcases lt_or_gt_of_ne (det_ne_zero_of_isSmoothOn he hz) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
    have hx' : (e x).det < 0 := by
      by_contra hc'
      push_neg at hc'
      obtain ⟨c, hcW, hc0⟩ := hc.intermediate_value hz hx hcont ⟨hneg.le, hc'⟩
      exact det_ne_zero_of_isSmoothOn he hcW hc0
    simp only [Frame.volumeDensity, det_coframe_eq_inv_det he hx, abs_of_neg hx', inv_neg, neg_one_mul]
  · refine ⟨1, Or.inl rfl, fun x hx => ?_⟩
    have hx' : 0 < (e x).det := by
      by_contra hc'
      push_neg at hc'
      obtain ⟨c, hcW, hc0⟩ := hc.intermediate_value hx hz hcont ⟨hc', hpos.le⟩
      exact det_ne_zero_of_isSmoothOn he hcW hc0
    simp only [Frame.volumeDensity, det_coframe_eq_inv_det he hx, abs_of_pos hx', one_mul]

theorem flat_isSmoothOn (W : Set RealFourSpace) (hW : IsOpen W) : Frame.flat.IsSmoothOn W :=
  ⟨hW, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem contDiffOn_coordinatePotential_and_fieldStrength_eq [Fact FieldStrengthPullbackNaturality] {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContDiffOn ℝ ∞ (coordinatePotential e A) W ∧
    (∀ x ∈ W, ∀ i j, fieldStrength Frame.flat (coordinatePotential e A) x i j =
      ∑ m, ∑ n, (matrixEntry (e.coframe x) m i * matrixEntry (e.coframe x) n j) • fieldStrength e A x m n) ∧
    ∀ x ∈ W, ∀ f, flatTopologicalChargeDensity f (coordinatePotential e A) x = (e.coframe x).det * topologicalChargeDensity f (fieldStrength e A x) := by
  have key := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e W W id e.coframe A (flat_isSmoothOn W he.isOpen) he
    contDiffOn_id (mapsTo_id W) (fun x hx => ?_) hA
  · exact ⟨key.1, key.2.1, fun x hx f => key.2.2.1 x hx f⟩
  · obtain ⟨L, hL⟩ := he.isInvertible x hx
    show fderiv ℝ id x ∘L ContinuousLinearMap.id ℝ RealFourSpace = e x ∘L (e x).inverse
    rw [← hL, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_comp_coe_symm, fderiv_id,
      ContinuousLinearMap.id_comp]

theorem abs_matrixEntry_le_norm (O : RealFourSpace →L[ℝ] RealFourSpace) (m i : Fin 4) : |matrixEntry O m i| ≤ ‖O‖ := by
  unfold matrixEntry
  calc |O (EuclideanSpace.single i 1) m| = ‖(O (EuclideanSpace.single i 1)).ofLp m‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖O (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖O‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := O.le_opNorm _
    _ = ‖O‖ := by rw [EuclideanSpace.norm_single, norm_one, mul_one]

theorem norm_fieldStrength_coordinatePotential_le [Fact FieldStrengthPullbackNaturality] {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) {x : RealFourSpace} (hx : x ∈ W) {K M : ℝ} (hK : ‖e.coframe x‖ ≤ K)
    (hM : ∀ m n, ‖fieldStrength e A x m n‖ ≤ M) (i j : Fin 4) :
    ‖fieldStrength Frame.flat (coordinatePotential e A) x i j‖ ≤ 16 * (K ^ 2 * M) := by
  rw [(contDiffOn_coordinatePotential_and_fieldStrength_eq he hA).2.1 x hx i j]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have b : ∀ m n, ‖(matrixEntry (e.coframe x) m i * matrixEntry (e.coframe x) n j) • fieldStrength e A x m n‖ ≤ K ^ 2 * M := by
    intro m n
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have h1 := (abs_matrixEntry_le_norm (e.coframe x) m i).trans hK
    have h2 := (abs_matrixEntry_le_norm (e.coframe x) n j).trans hK
    have h3 := hM m n
    have : |matrixEntry (e.coframe x) m i| * |matrixEntry (e.coframe x) n j| ≤ K ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) hK0
    exact mul_le_mul this h3 (norm_nonneg _) (by positivity)
  calc ‖∑ m, ∑ n, (matrixEntry (e.coframe x) m i * matrixEntry (e.coframe x) n j) • fieldStrength e A x m n‖
      ≤ ∑ m : Fin 4, ∑ n : Fin 4, K ^ 2 * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => b m n)
    _ = 16 * (K ^ 2 * M) := by simp; ring

end EnergyAtomQuantization
end MonopoleEquations
