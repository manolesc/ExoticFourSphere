import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimate

theorem exists_contDiff_eq_one_nhdsSet_eq_zero_off {K L : Set RealFourSpace} (hK : IsCompact K) (h : K ⊆ interior L) :
    ∃ χ : RealFourSpace → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ (∀ x ∉ L, χ x = 0) := by
  obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, RealFourSpace)
    (n := (⊤ : ℕ∞)) hK.isClosed h
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, h1, h0⟩

theorem natCast_le_infty (n : ℕ) : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem jetNormSq_congr_of_eventuallyEq {k : ℕ} {f g : RealFourSpace → A} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) : jetNormSq k f x = jetNormSq k g x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem jetNormSq_succ (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) :
    jetNormSq (k + 1) f x = ‖f x‖ ^ 2 + jetNormSq k (fderiv ℝ f) x := by
  unfold jetNormSq
  rw [Finset.sum_range_succ', add_comm]
  simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_fderiv]

theorem jetNormSq_le_succ (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq k f x ≤ jetNormSq (k + 1) f x := by
  unfold jetNormSq
  rw [Finset.sum_range_succ _ (k + 1)]
  exact le_add_of_nonneg_right (by positivity)

theorem jetNormSq_zero (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq]

theorem continuousOn_jetNormSq {U : Set RealFourSpace} (hU : IsOpen U) {k : ℕ} {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (jetNormSq k f) U := by
  unfold jetNormSq
  refine continuousOn_finsetSum _ fun j _ => ?_
  refine (ContinuousOn.pow ?_ 2)
  exact ((hf.continuousOn_iteratedFDerivWithin (natCast_le_infty j) hU.uniqueDiffOn).congr
    (fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm)).norm

theorem continuous_jetNormSq {k : ℕ} {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) : Continuous (jetNormSq k f) := by
  rw [← continuousOn_univ]; exact continuousOn_jetNormSq isOpen_univ hf.contDiffOn

theorem setIntegral_mono_of_nonneg {K : Set RealFourSpace} (hK : IsCompact K) {g h : RealFourSpace → ℝ} (hg : ∀ x ∈ K, 0 ≤ g x)
    (hh : IntegrableOn h K) (hgh : ∀ x ∈ K, g x ≤ h x) : ∫ x in K, g x ≤ ∫ x in K, h x :=
  integral_mono_of_nonneg (ae_restrict_of_forall_mem hK.isClosed.measurableSet hg) hh
    (ae_restrict_of_forall_mem hK.isClosed.measurableSet hgh)

theorem setIntegral_mono_set_of_nonneg {K K' : Set RealFourSpace} (hK' : IsCompact K') (hKK : K ⊆ K') {h : RealFourSpace → ℝ}
    (hh : IntegrableOn h K') (h0 : ∀ x ∈ K', 0 ≤ h x) : ∫ x in K, h x ≤ ∫ x in K', h x :=
  setIntegral_mono_set hh (ae_restrict_of_forall_mem hK'.isClosed.measurableSet h0)
    (Eventually.of_forall hKK)

end FirstOrderOperatorEstimate
end MonopoleEquations
