import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCompactness

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → V) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem jetNormSq_zero (f : RealFourSpace → V) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem jetNormSq_succ (k : ℕ) (f : RealFourSpace → V) (x : RealFourSpace) :
    jetNormSq (k + 1) f x = ‖f x‖ ^ 2 + jetNormSq k (fderiv ℝ f) x := by
  unfold jetNormSq
  rw [Finset.sum_range_succ']
  simp only [norm_iteratedFDeriv_zero, ← norm_iteratedFDeriv_fderiv]
  ring

theorem jetNormSq_one (f : RealFourSpace → V) (x : RealFourSpace) : jetNormSq 1 f x = ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 := by
  rw [jetNormSq_succ, jetNormSq_zero]

theorem jetNormSq_mono (f : RealFourSpace → V) (x : RealFourSpace) {k l : ℕ} (h : k ≤ l) : jetNormSq k f x ≤ jetNormSq l f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => by positivity)

theorem continuous_jetNormSq {f : RealFourSpace → V} (hf : ContDiff ℝ ∞ f) (k : ℕ) : Continuous (jetNormSq k f) := by
  unfold jetNormSq
  exact continuous_finsetSum _ (fun j _ =>
    ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.pow 2))

theorem jetNormSq_eq_zero_of_not_mem_tsupport {f : RealFourSpace → V} (k : ℕ) {x : RealFourSpace} (hx : x ∉ tsupport f) : jetNormSq k f x = 0 := by
  unfold jetNormSq
  apply Finset.sum_eq_zero
  intro j _
  have : iteratedFDeriv ℝ j f x = 0 := by
    by_contra h
    exact hx (support_iteratedFDeriv_subset j (Function.mem_support.mpr h))
  simp [this]

theorem hasCompactSupport_of_tsupport_subset {f : RealFourSpace → V} {S : Set RealFourSpace} (hS : IsCompact S) (h : tsupport f ⊆ S) :
    HasCompactSupport f :=
  hS.of_isClosed_subset (isClosed_tsupport _) h

theorem hasCompactSupport_jetNormSq {f : RealFourSpace → V} (hf : HasCompactSupport f) (k : ℕ) : HasCompactSupport (jetNormSq k f) :=
  hf.mono' (fun x hx => by
    by_contra h
    exact (Function.mem_support.mp hx) (jetNormSq_eq_zero_of_not_mem_tsupport k h))

theorem integrable_jetNormSq {f : RealFourSpace → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    Integrable (jetNormSq k f) :=
  (continuous_jetNormSq hf k).integrable_of_hasCompactSupport (hasCompactSupport_jetNormSq hc k)

theorem integralJetNormSq_mono_order {f : RealFourSpace → V} {S : Set RealFourSpace} (hS : IsCompact S) (hf : ContDiff ℝ ∞ f) {k l : ℕ}
    (h : k ≤ l) : integralJetNormSq S k f ≤ integralJetNormSq S l f :=
  setIntegral_mono ((continuous_jetNormSq hf k).continuousOn.integrableOn_compact hS)
    ((continuous_jetNormSq hf l).continuousOn.integrableOn_compact hS) (fun x => jetNormSq_mono f x h)

theorem integralJetNormSq_mono_set {f : RealFourSpace → V} {S T : Set RealFourSpace} (hT : IsCompact T) (hST : S ⊆ T)
    (hf : ContDiff ℝ ∞ f) (k : ℕ) : integralJetNormSq S k f ≤ integralJetNormSq T k f :=
  setIntegral_mono_set ((continuous_jetNormSq hf k).continuousOn.integrableOn_compact hT)
    (Filter.Eventually.of_forall (jetNormSq_nonneg k f)) hST.eventuallyLE

theorem integralJetNormSq_nonneg (S : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → V) : 0 ≤ integralJetNormSq S k f :=
  setIntegral_nonneg_of_ae (Filter.Eventually.of_forall (jetNormSq_nonneg k f))

theorem integralJetNormSq_le_univ {f : RealFourSpace → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (S : Set RealFourSpace)
    (k : ℕ) : integralJetNormSq S k f ≤ integralJetNormSq Set.univ k f := by
  unfold integralJetNormSq
  rw [Measure.restrict_univ]
  exact setIntegral_le_integral (integrable_jetNormSq hf hc k)
    (Filter.Eventually.of_forall (jetNormSq_nonneg k f))

theorem integralJetNormSq_univ_eq_of_tsupport_subset {f : RealFourSpace → V} {S : Set RealFourSpace} (hsupp : tsupport f ⊆ S) (k : ℕ) :
    integralJetNormSq Set.univ k f = integralJetNormSq S k f := by
  unfold integralJetNormSq
  rw [Measure.restrict_univ]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => jetNormSq_eq_zero_of_not_mem_tsupport k
    (fun h => hx (hsupp h)))).symm

theorem integralJetNormSq_univ_zero (f : RealFourSpace → V) : integralJetNormSq Set.univ 0 f = ∫ x, ‖f x‖ ^ 2 := by
  unfold integralJetNormSq
  rw [Measure.restrict_univ]
  simp only [jetNormSq_zero]

theorem exists_isMollifierProfile : ∃ ρ : RealFourSpace → ℝ, IsMollifierProfile ρ := by
  let b : ContDiffBump (0 : RealFourSpace) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, ?_, fun x => b.nonneg_normed x,
    fun x => b.normed_neg x, b.integral_normed⟩⟩
  intro x hx
  have : x ∉ Function.support (b.normed volume) := by
    rw [b.support_normed_eq]
    simp only [Metric.mem_ball, dist_zero_right, not_lt]
    exact hx
  exact Function.notMem_support.mp this

end JetNormCompactness
end MonopoleEquations
