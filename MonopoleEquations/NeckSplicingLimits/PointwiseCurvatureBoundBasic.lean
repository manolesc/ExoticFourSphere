import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseCurvatureBound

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

theorem norm_fieldStrength_sq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    ‖fieldStrength e A x‖ ^ 2 = ∑ i, ∑ j, ‖fieldStrength e A x i j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]

theorem continuousOn_norm_fieldStrength_sq {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fun y => ‖fieldStrength e A y‖ ^ 2) W := by
  have : ContinuousOn (fun y => ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) W :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuousOn_fieldStrength_apply he hA i j).norm).pow 2
  simpa only [norm_fieldStrength_sq] using this

theorem iteratedCovariantDerivNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem measurableSet_annulus (z : RealFourSpace) (c d : ℝ) : MeasurableSet (annulus z c d) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem annulus_subset_ball (z : RealFourSpace) (c d : ℝ) : annulus z c d ⊆ ball z d := sdiff_subset

theorem annulus_mono {z : RealFourSpace} {c d c' d' : ℝ} (h1 : c' ≤ c) (h2 : d ≤ d') : annulus z c d ⊆ annulus z c' d' := by
  intro y ⟨hy1, hy2⟩
  refine ⟨mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hy1) h2), fun h => hy2 ?_⟩
  exact mem_closedBall.2 (le_trans (mem_closedBall.1 h) h1)

theorem ball_subset_annulus {z y : RealFourSpace} {c d ρ : ℝ} (h1 : c + ρ < dist y z) (h2 : dist y z + ρ ≤ d) :
    ball y ρ ⊆ annulus z c d := by
  intro w hw
  have hw' := mem_ball.1 hw
  refine ⟨mem_ball.2 ?_, fun h => ?_⟩
  · linarith [dist_triangle w y z]
  · have := mem_closedBall.1 h
    linarith [dist_triangle_left y z w, dist_comm w y]

theorem setIntegral_mono_of_nonneg_of_subset {f : RealFourSpace → ℝ} {U s t : Set RealFourSpace} (hf : IntegrableOn f U) (h0 : ∀ x ∈ U, 0 ≤ f x)
    (ht : MeasurableSet t) (htU : t ⊆ U) (hst : s ⊆ t) : (∫ x in s, f x) ≤ ∫ x in t, f x :=
  setIntegral_mono_set (hf.mono_set htU) (ae_restrict_of_forall_mem ht fun x hx => h0 x (htU hx))
    hst.eventuallyLE

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (he : e.IsSmoothOn U) (hV : IsOpen V) (h : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, he.contDiffOn.mono h, fun x hx => he.isInvertible x (h hx)⟩

theorem frameBoundedOn_mono {e : Frame} {U V : Set RealFourSpace} {k : ℕ} {K : ℝ} (he : FrameBoundedOn e U k K) (h : V ⊆ U) :
    FrameBoundedOn e V k K := fun x hx => he x (h hx)

end PointwiseCurvatureBound
end MonopoleEquations
