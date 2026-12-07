import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeSequenceLimit
variable {r s : ℕ}

def intertwiningDefect (p : (RealFourSpace →L[ℝ] RealFourSpace) × GaugeAmbientAlgebra r s × CotangentTensor (InfinitesimalGaugeAlgebra r s) × CotangentTensor (InfinitesimalGaugeAlgebra r s)) : RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s :=
  ∑ i : Fin 4, ((piLpProj ℝ i : RealFourSpace →L[ℝ] ℝ) ∘L p.1).smulRight
    (p.2.1 * InfinitesimalGaugeAlgebra.toGaugeAlgebra (p.2.2.1 i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (p.2.2.2 i) * p.2.1)

theorem intertwiningDefect_apply (c : RealFourSpace →L[ℝ] RealFourSpace) (g : GaugeAmbientAlgebra r s) (a b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (v : RealFourSpace) :
    intertwiningDefect (c, g, a, b) v = ∑ i : Fin 4, (c v) i • (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * g) := by
  simp [intertwiningDefect]

theorem contDiff_intertwiningDefect : ContDiff ℝ ∞ (intertwiningDefect : _ → RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s) := by
  unfold intertwiningDefect
  refine ContDiff.sum fun i _ => ?_
  have h1 : ContDiff ℝ ∞ fun p : (RealFourSpace →L[ℝ] RealFourSpace) × GaugeAmbientAlgebra r s × CotangentTensor (InfinitesimalGaugeAlgebra r s) × CotangentTensor (InfinitesimalGaugeAlgebra r s) =>
      (piLpProj ℝ i : RealFourSpace →L[ℝ] ℝ) ∘L p.1 := contDiff_const.clm_comp contDiff_fst
  have hg : ContDiff ℝ ∞ fun p : (RealFourSpace →L[ℝ] RealFourSpace) × GaugeAmbientAlgebra r s × CotangentTensor (InfinitesimalGaugeAlgebra r s) × CotangentTensor (InfinitesimalGaugeAlgebra r s) => p.2.1 :=
    contDiff_fst.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun p : (RealFourSpace →L[ℝ] RealFourSpace) × GaugeAmbientAlgebra r s × CotangentTensor (InfinitesimalGaugeAlgebra r s) × CotangentTensor (InfinitesimalGaugeAlgebra r s) =>
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (p.2.2.1 i) :=
    InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have hb : ContDiff ℝ ∞ fun p : (RealFourSpace →L[ℝ] RealFourSpace) × GaugeAmbientAlgebra r s × CotangentTensor (InfinitesimalGaugeAlgebra r s) × CotangentTensor (InfinitesimalGaugeAlgebra r s) =>
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (p.2.2.2 i) :=
    InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact h1.smulRight ((hg.mul ha).sub (hb.mul hg))

theorem norm_piLpProj_comp_le (c : RealFourSpace →L[ℝ] RealFourSpace) (i : Fin 4) : ‖(piLpProj ℝ i : RealFourSpace →L[ℝ] ℝ) ∘L c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, piLpProj_apply]
  exact (PiLp.norm_apply_le (c v) i).trans (c.le_opNorm v)

theorem norm_intertwiningDefect_sub_le (c : RealFourSpace →L[ℝ] RealFourSpace) (g g' : GaugeAmbientAlgebra r s) (a b b' : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    ‖intertwiningDefect (c, g, a, b) - intertwiningDefect (c, g', a, b')‖ ≤
      4 * ‖c‖ * (‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ * ((‖a‖ + ‖b‖) * ‖g - g'‖ + ‖b - b'‖ * ‖g'‖)) := by
  set T := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖
  have key : ∀ i : Fin 4, ‖(g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * g) -
      (g' * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b' i) * g')‖ ≤ T * ((‖a‖ + ‖b‖) * ‖g - g'‖ + ‖b - b'‖ * ‖g'‖) := by
    intro i
    have he : (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * g) - (g' * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b' i) * g')
        = (g - g') * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * (g - g') - InfinitesimalGaugeAlgebra.toGaugeAlgebra ((b - b') i) * g' := by
      have : InfinitesimalGaugeAlgebra.toGaugeAlgebra ((b - b') i) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b' i) := by
        rw [← map_sub]; rfl
      rw [this]; noncomm_ring
    rw [he]
    have t1 : ‖(g - g') * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i)‖ ≤ ‖g - g'‖ * (T * ‖a‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((InfinitesimalGaugeAlgebra.toGaugeAlgebra.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le a i) (norm_nonneg _))) (norm_nonneg _))
    have t2 : ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * (g - g')‖ ≤ (T * ‖b‖) * ‖g - g'‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((InfinitesimalGaugeAlgebra.toGaugeAlgebra.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le b i) (norm_nonneg _))) (norm_nonneg _))
    have t3 : ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ((b - b') i) * g'‖ ≤ (T * ‖b - b'‖) * ‖g'‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((InfinitesimalGaugeAlgebra.toGaugeAlgebra.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (b - b') i) (norm_nonneg _))) (norm_nonneg _))
    calc _ ≤ ‖(g - g') * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * (g - g')‖ + ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ((b - b') i) * g'‖ :=
          norm_sub_le _ _
      _ ≤ ‖(g - g') * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i)‖ + ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * (g - g')‖ + ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ((b - b') i) * g'‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by nlinarith [t1, t2, t3]
  have hs : intertwiningDefect (c, g, a, b) - intertwiningDefect (c, g', a, b') = ∑ i : Fin 4, ((piLpProj ℝ i : RealFourSpace →L[ℝ] ℝ) ∘L c).smulRight
      ((g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * g) - (g' * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b' i) * g')) := by
    unfold intertwiningDefect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext1 v; simp [smul_sub]
  rw [hs]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i : Fin 4, ‖((piLpProj ℝ i : RealFourSpace →L[ℝ] ℝ) ∘L c).smulRight
      ((g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * g) - (g' * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b' i) * g'))‖ ≤
      ‖c‖ * (T * ((‖a‖ + ‖b‖) * ‖g - g'‖ + ‖b - b'‖ * ‖g'‖)) := by
    intro i
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (norm_piLpProj_comp_le c i) (key i) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  simp; ring_nf; rfl

theorem intertwiningDefect_zero (c : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : intertwiningDefect (c, (0 : GaugeAmbientAlgebra r s), a, 0) = 0 := by
  simp [intertwiningDefect]

theorem norm_intertwiningDefect_le (c : RealFourSpace →L[ℝ] RealFourSpace) (g : GaugeAmbientAlgebra r s) (a b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    ‖intertwiningDefect (c, g, a, b)‖ ≤
      4 * ‖c‖ * (‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖ * ((‖a‖ + ‖b‖) * ‖g‖)) := by
  have := norm_intertwiningDefect_sub_le c g 0 a b 0
  simpa [intertwiningDefect_zero] using this

theorem sum_smul_single_eq (w : RealFourSpace) : ∑ i : Fin 4, w i • EuclideanSpace.single i (1 : ℝ) = w := by
  simpa using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w

theorem fderiv_eq_intertwiningDefect (e : Frame) (y : RealFourSpace) (hinv : (e y).IsInvertible) (f : RealFourSpace → GaugeAmbientAlgebra r s)
    (a b : CotangentTensor (InfinitesimalGaugeAlgebra r s))
    (hd : ∀ i, e.directionalDeriv i f y = f y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * f y) :
    fderiv ℝ f y = intertwiningDefect ((e y).inverse, f y, a, b) := by
  obtain ⟨M, hM⟩ := hinv
  ext1 v
  rw [intertwiningDefect_apply]
  have hv : v = e y ((e y).inverse v) := by
    rw [← hM, ContinuousLinearMap.inverse_equiv]; simp
  conv_lhs => rw [hv, ← sum_smul_single_eq ((e y).inverse v)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hd i]
  rfl

theorem intertwiningDefect_basisVector (e : Frame) (y : RealFourSpace) (hinv : (e y).IsInvertible) (g : GaugeAmbientAlgebra r s)
    (a b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (i : Fin 4) :
    intertwiningDefect ((e y).inverse, g, a, b) (e.basisVector i y) = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (b i) * g := by
  obtain ⟨M, hM⟩ := hinv
  rw [intertwiningDefect_apply]
  have : (e y).inverse (e.basisVector i y) = EuclideanSpace.single i 1 := by
    rw [Frame.basisVector, ← hM, ContinuousLinearMap.inverse_equiv]; simp
  rw [this, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem contDiffOn_frame_inverse (e : Frame) (U : Set RealFourSpace) (he : e.IsSmoothOn U) :
    ContDiffOn ℝ ∞ (fun y => (e y).inverse) U := fun y hy =>
  (he.isInvertible y hy).contDiffAt_map_inverse.comp_contDiffWithinAt y (he.contDiffOn y hy)

end GaugeSequenceLimit
end MonopoleEquations
