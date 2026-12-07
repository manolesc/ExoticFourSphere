import MonopoleEquations.WeightedAnalysis.ComplexProjectionDerivativeBounds
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatCompactJetEmbedding
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetIntegralClosability
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothFunctionsCompleteness
open scoped Topology ContDiff
open MeasureTheory Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ComplexPairCoordinates
open WeightedPuncturedPlane

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem scaledJetNormSq_nonneg (k : ℕ) (g : ℂ → V) (z : ℂ) : 0 ≤ scaledJetNormSq k g z := by
  unfold scaledJetNormSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jetNormSq_nonneg (k : ℕ) (F : RealFourSpace → V) (x : RealFourSpace) : 0 ≤ jetNormSq k F x := by
  unfold jetNormSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (F : RealFourSpace → V) : 0 ≤ integralJetNormSq K k F :=
  integral_nonneg fun x => jetNormSq_nonneg k F x

theorem jetNormSq_zero (F : RealFourSpace → V) (x : RealFourSpace) : jetNormSq 0 F x = ‖F x‖ ^ 2 := by
  unfold jetNormSq; simp [norm_iteratedFDeriv_zero]

theorem jetNormSq_congr_of_eventuallyEq (k : ℕ) {F G : RealFourSpace → V} {x : RealFourSpace} (h : F =ᶠ[𝓝 x] G) : jetNormSq k F x = jetNormSq k G x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem continuousOn_jetNormSq (k : ℕ) {F : RealFourSpace → V} {U : Set RealFourSpace} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContinuousOn (jetNormSq k F) U := by
  unfold jetNormSq
  refine continuousOn_finsetSum _ fun j _ => ?_
  have := hF.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn
  exact (this.congr fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm).norm.pow 2

theorem continuousOn_scaledJetNormSq [Fact ScaledJetCalculus] (k : ℕ) (g : ℂ → V) (hg : ContDiffOn ℝ ∞ g originComplement) : ContinuousOn (scaledJetNormSq k g) originComplement :=
  (((Fact.out : ScaledJetCalculus) V V V k).1 g hg).1

theorem contDiffOn_comp_fstComplexProj {g : ℂ → V} (hg : ContDiffOn ℝ ∞ g originComplement) : ContDiffOn ℝ ∞ (g ∘ fstComplexProj) (fstComplexProj ⁻¹' originComplement) :=
  hg.comp fstComplexProj.contDiff.contDiffOn fun _ hx => hx

theorem setIntegral_scaledJetNormSq_mono_set [Fact ScaledJetCalculus] (k : ℕ) {g : ℂ → V} (hg : ContDiffOn ℝ ∞ g originComplement) {A A' : Set ℂ}
    (hA : A ⊆ A') (hA' : IsCompact A') (hAO : A' ⊆ originComplement) :
    ∫ z in A, scaledJetNormSq k g z ≤ ∫ z in A', scaledJetNormSq k g z :=
  setIntegral_mono_set (((continuousOn_scaledJetNormSq k g hg).mono hAO).integrableOn_compact hA')
    (ae_of_all _ fun z => scaledJetNormSq_nonneg k g z) hA.eventuallyLE

theorem exists_integralJetNormSq_comp_comparable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] (k : ℕ) (R0 : ℝ) : ∃ M, 0 < M ∧ ∀ g : ℂ → V,
    ContDiffOn ℝ ∞ g originComplement → ∀ A B : Set ℂ, IsCompact A → A ⊆ {z | z ∈ originComplement ∧ slowWeight z ≤ R0} → IsCompact B →
      integralJetNormSq (complexPairPreimage A B) k (g ∘ fstComplexProj) ≤ M * (volume.real B * ∫ z in A, scaledJetNormSq k g z) ∧
      volume.real B * ∫ z in A, scaledJetNormSq k g z ≤ M * integralJetNormSq (complexPairPreimage A B) k (g ∘ fstComplexProj) := by
  obtain ⟨c, hc, hc1, hcl⟩ := exists_pos_le_lengthScale_of_slowWeight_le R0
  obtain ⟨M, hM, hcmp⟩ := exists_bound_jetNormSq_comp_scaledJetNormSq (W := V) k hc hc1
  refine ⟨M, hM, fun g hg A B hA hAs hB => ?_⟩
  have hLc := isCompact_complexPairPreimage hA hB
  have hLO : complexPairPreimage A B ⊆ fstComplexProj ⁻¹' originComplement := fun x hx => (hAs (fstComplexProj_mem_of_mem_complexPairPreimage hx)).1
  have hpt : ∀ x ∈ complexPairPreimage A B, jetNormSq k (g ∘ fstComplexProj) x ≤ M * scaledJetNormSq k g (fstComplexProj x) ∧ scaledJetNormSq k g (fstComplexProj x) ≤ M * jetNormSq k (g ∘ fstComplexProj) x :=
    fun x hx => by
      have hz := hAs (fstComplexProj_mem_of_mem_complexPairPreimage hx)
      exact hcmp g hg x hz.1 (hcl _ hz.1 hz.2).1 (hcl _ hz.1 hz.2).2
  have hJ : ContinuousOn (jetNormSq k (g ∘ fstComplexProj)) (fstComplexProj ⁻¹' originComplement) := continuousOn_jetNormSq k isOpen_preimage_puncturedPlane (contDiffOn_comp_fstComplexProj hg)
  have hjl : ContinuousOn (fun x => scaledJetNormSq k g (fstComplexProj x)) (fstComplexProj ⁻¹' originComplement) :=
    (continuousOn_scaledJetNormSq k g hg).comp fstComplexProj.continuous.continuousOn fun _ hx => hx
  have i1 : IntegrableOn (jetNormSq k (g ∘ fstComplexProj)) (complexPairPreimage A B) := (hJ.mono hLO).integrableOn_compact hLc
  have i2 : IntegrableOn (fun x => scaledJetNormSq k g (fstComplexProj x)) (complexPairPreimage A B) := (hjl.mono hLO).integrableOn_compact hLc
  have hms : MeasurableSet (complexPairPreimage A B) := (isClosed_complexPairPreimage hA hB).measurableSet
  rw [← setIntegral_complexPairPreimage_comp_fstComplexProj (scaledJetNormSq k g) A B]
  unfold integralJetNormSq
  constructor
  · rw [← integral_const_mul]
    exact setIntegral_mono_on i1 (Integrable.const_mul i2 M) hms fun x hx => (hpt x hx).1
  · rw [← integral_const_mul]
    exact setIntegral_mono_on i2 (Integrable.const_mul i1 M) hms fun x hx => (hpt x hx).2

end

theorem continuousOn_slowWeight [Fact ScaleFunctionsProperties] : ContinuousOn slowWeight originComplement := by
  obtain ⟨-, -, -, -, -, -, hrho, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact hrho.contDiffOn.continuousOn

theorem isOpen_slowWeight_lt [Fact ScaleFunctionsProperties] (a : ℝ) : IsOpen {z | z ∈ originComplement ∧ slowWeight z < a} :=
  continuousOn_slowWeight.isOpen_inter_preimage isOpen_puncturedPlane isOpen_Iio

theorem isCompact_slowWeight_le [Fact ScaleFunctionsProperties] (a : ℝ) : IsCompact {z | z ∈ originComplement ∧ slowWeight z ≤ a} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hc, -⟩ := (Fact.out : ScaleFunctionsProperties)
  exact hc a

theorem slowWeight_sublevel_mono {a b : ℝ} (h : a ≤ b) : {z | z ∈ originComplement ∧ slowWeight z ≤ a} ⊆ {z | z ∈ originComplement ∧ slowWeight z ≤ b} :=
  fun _ hz => ⟨hz.1, hz.2.trans h⟩

theorem slowWeight_sublevel_subset_puncturedPlane (a : ℝ) : {z | z ∈ originComplement ∧ slowWeight z ≤ a} ⊆ originComplement := fun _ hz => hz.1

theorem compactNesting_complexPairPreimage [Fact ScaleFunctionsProperties] (R : ℝ) : CompactNesting (complexPairPreimage {z | z ∈ originComplement ∧ slowWeight z ≤ R} (closedBall 0 1))
    (complexPairPreimage {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1 / 2} (closedBall 0 2)) (complexPairPreimage {z | z ∈ originComplement ∧ slowWeight z < R + 1} univ) where
  isCompact_inner := isCompact_complexPairPreimage (isCompact_slowWeight_le R) (isCompact_closedBall 0 1)
  isCompact_outer := isCompact_complexPairPreimage (isCompact_slowWeight_le _) (isCompact_closedBall 0 2)
  isOpen := isOpen_complexPairPreimage (isOpen_slowWeight_lt _) isOpen_univ
  subset_interior := complexPairPreimage_subset_interior (A0 := {z | z ∈ originComplement ∧ slowWeight z < R + 1 / 2}) (B0 := ball 0 2)
    (fun z hz => ⟨hz.1, by linarith [hz.2]⟩) (closedBall_subset_ball (by norm_num)) (isOpen_slowWeight_lt _)
    isOpen_ball (fun z hz => ⟨hz.1, hz.2.le⟩) ball_subset_closedBall
  subset_open := complexPairPreimage_mono (fun z hz => ⟨hz.1, by linarith [hz.2]⟩) (subset_univ _)

theorem complexPairPreimage_subset_preimage (a : ℝ) : complexPairPreimage {z | z ∈ originComplement ∧ slowWeight z < a} univ ⊆ fstComplexProj ⁻¹' originComplement := fun _ hx => (fstComplexProj_mem_of_mem_complexPairPreimage hx).1

end ComplexPairCoordinates
end MonopoleEquations
