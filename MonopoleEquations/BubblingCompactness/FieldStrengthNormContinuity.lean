import MonopoleEquations.BubblingCompactness.TopologicalChargeDensityBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusChargeEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def fieldStrengthNormSq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : ℝ := ∑ i, ∑ j, ‖fieldStrength e A x i j‖ ^ 2

theorem fieldStrengthNormSq_nonneg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ fieldStrengthNormSq e A x := by
  unfold fieldStrengthNormSq; positivity

theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x := by
  unfold iteratedCovariantDerivNormSq; positivity

theorem iteratedCovariantDerivNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  unfold iteratedCovariantDerivNormSq
  rw [Fintype.sum_unique]
  rfl

theorem jetNormSq_zero_eq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (x : RealFourSpace) :
    D.jetNormSq P 0 x = fieldStrengthNormSq D.frame D.potential x + iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor x := by
  unfold LocalConfiguration.jetNormSq fieldStrengthNormSq
  simp only [iteratedCovariantDerivNormSq_zero]
  rfl

theorem jetNormSq_zero_nonneg (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (x : RealFourSpace) : 0 ≤ D.jetNormSq P 0 x := by
  rw [jetNormSq_zero_eq]; exact add_nonneg (fieldStrengthNormSq_nonneg _ _ _) (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)

theorem fieldStrengthNormSq_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (x : RealFourSpace) : fieldStrengthNormSq D.frame D.potential x ≤ D.jetNormSq P 0 x := by
  rw [jetNormSq_zero_eq]; linarith [iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) 1 D.spinor x]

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

theorem continuousOn_fieldStrength {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) (m n : Fin 4) : ContinuousOn (fun y => fieldStrength e A y m n) W := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) W := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have cj : ∀ j, ContinuousOn (fun z => A z j) W := fun j => (comp j).continuousOn
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (A y m) (A y n)) W :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have hs : ContinuousOn (fun y => ∑ k, e.structureCoeff m n k y • A y k) W :=
    continuousOn_finset_sum _ fun k _ => (continuousOn_structureCoeff he m n k).smul (cj k)
  exact (((continuousOn_directionalDeriv he (comp n) m).sub (continuousOn_directionalDeriv he (comp m) n)).add hbr).sub hs

theorem continuousOn_fieldStrengthNormSq {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fieldStrengthNormSq e A) W := by
  unfold fieldStrengthNormSq
  exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    ((continuousOn_fieldStrength he hA i j).norm).pow 2

theorem flat_isSmoothOn (W : Set RealFourSpace) (hW : IsOpen W) : Frame.flat.IsSmoothOn W :=
  ⟨hW, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem continuous_topologicalChargeDensity (f : GaugeFactor r s) : Continuous fun F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => topologicalChargeDensity f F := by
  unfold topologicalChargeDensity
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun α _ => ?_
  have hP : Continuous fun F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => selfDualComponents _ F a α :=
    ((piLpProj ℝ α).comp ((piLpProj (InfinitesimalGaugeAlgebra r s) a).comp (selfDualComponents (InfinitesimalGaugeAlgebra r s)))).continuous
  have hM : Continuous fun F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) => antiSelfDualComponents _ F a α :=
    ((piLpProj ℝ α).comp ((piLpProj (InfinitesimalGaugeAlgebra r s) a).comp (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)))).continuous
  by_cases h : α.factor = f
  · simp only [h, if_true]; exact (hP.pow 2).sub (hM.pow 2)
  · simp only [h, if_false]; exact continuous_const

theorem continuousOn_flatTopologicalChargeDensity {W : Set RealFourSpace} (hW : IsOpen W) {B : GaugePotential r s} (hB : ContDiffOn ℝ ∞ B W)
    (f : GaugeFactor r s) : ContinuousOn (flatTopologicalChargeDensity f B) W := by
  have h : ContinuousOn (fun y => fieldStrength Frame.flat B y) W := by
    have : ∀ m, ContinuousOn (fun y => fieldStrength Frame.flat B y m) W := fun m =>
      (PiLp.continuous_toLp 2 _).comp_continuousOn
        (continuousOn_pi.2 fun n => continuousOn_fieldStrength (flat_isSmoothOn W hW) hB m n)
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 this)
  exact (continuous_topologicalChargeDensity f).comp_continuousOn h

theorem isOpen_annulus (z : RealFourSpace) (c d : ℝ) : IsOpen (annulus z c d) :=
  isOpen_ball.sdiff isClosed_closedBall

theorem measurableSet_annulus (z : RealFourSpace) (c d : ℝ) : MeasurableSet (annulus z c d) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem annulus_subset_annulus {z : RealFourSpace} {c d c' d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) : annulus z c' d' ⊆ annulus z c d :=
  fun y ⟨h1, h2⟩ => ⟨ball_subset_ball hd h1, fun h => h2 (closedBall_subset_closedBall hc h)⟩

theorem integrableOn_annulus_of_continuousOn {F : Type} [NormedAddCommGroup F] {f : RealFourSpace → F} {z : RealFourSpace} {c d c' d' : ℝ}
    (hf : ContinuousOn f (annulus z c d)) (hc : c < c') (hd : d' < d) : IntegrableOn f (annulus z c' d') := by
  have hK : IsCompact (closedBall z d' \ ball z c') := (isCompact_closedBall z d').diff isOpen_ball
  have hKs : closedBall z d' \ ball z c' ⊆ annulus z c d := by
    intro y ⟨h1, h2⟩
    rw [mem_closedBall] at h1; rw [mem_ball, not_lt] at h2
    exact ⟨mem_ball.2 (by linarith), fun h => by rw [mem_closedBall] at h; linarith⟩
  refine ((hf.mono hKs).integrableOn_compact hK).mono_set ?_
  intro y ⟨h1, h2⟩
  rw [mem_ball] at h1; rw [mem_closedBall, not_le] at h2
  exact ⟨mem_closedBall.2 h1.le, fun h => by rw [mem_ball] at h; linarith⟩

end AnnulusChargeEstimates
end MonopoleEquations
