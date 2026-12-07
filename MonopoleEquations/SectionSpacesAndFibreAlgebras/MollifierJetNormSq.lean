import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped Topology ContDiff
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FirstOrderMollifierCommutator

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma jetNormSq_zero (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq]

lemma jetNormSq_succ (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) :
    jetNormSq (k + 1) f x = jetNormSq k f x + ‖iteratedFDeriv ℝ (k + 1) f x‖ ^ 2 := by
  simp only [jetNormSq, Finset.sum_range_succ _ (k + 1)]

lemma jetNormSq_le_succ (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq k f x ≤ jetNormSq (k + 1) f x := by
  rw [jetNormSq_succ]; linarith [sq_nonneg ‖iteratedFDeriv ℝ (k + 1) f x‖]

lemma jetNormSq_mono {j k : ℕ} (h : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq j f x ≤ jetNormSq k f x := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (jetNormSq_le_succ k f x)

lemma jetNormSq_succ_eq_norm_sq_add_sum (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) :
    jetNormSq (k + 1) f x = ‖f x‖ ^ 2 +
      ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ (j + 1) f x‖ ^ 2 := by
  unfold jetNormSq; rw [Finset.sum_range_succ']; simp; ring

lemma contDiffAt_of_contDiff_infty {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (x : RealFourSpace) (j : ℕ) : ContDiffAt ℝ j f x :=
  hf.contDiffAt.of_le (by exact_mod_cast le_top)

lemma differentiable_of_contDiff_infty {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

lemma continuous_jetNormSq {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (k : ℕ) : Continuous (jetNormSq k f) := by
  show Continuous fun x => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2
  exact continuous_finsetSum _ fun j _ =>
    ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).pow 2

lemma jetNormSq_eq_zero_of_not_mem_tsupport {f : RealFourSpace → A} {x : RealFourSpace} (hx : x ∉ tsupport f) (k : ℕ) : jetNormSq k f x = 0 := by
  unfold jetNormSq
  refine Finset.sum_eq_zero fun j _ => ?_
  have : iteratedFDeriv ℝ j f x = 0 := by
    by_contra h; exact hx (support_iteratedFDeriv_subset j h)
  simp [this]

lemma hasCompactSupport_of_forall_eq_zero_imp {B : Type} [Zero B] {g : RealFourSpace → A} {F : RealFourSpace → B} (hs : HasCompactSupport g)
    (h : ∀ x, g x = 0 → F x = 0) : HasCompactSupport F :=
  hs.mono' fun x hx => subset_tsupport _ fun h' => hx (h x h')

lemma tsupport_subset_of_forall_eq_zero_imp {B : Type} [Zero B] {g : RealFourSpace → A} {F : RealFourSpace → B}
    (h : ∀ x, g x = 0 → F x = 0) : tsupport F ⊆ tsupport g :=
  closure_minimal (fun x hx => subset_tsupport _ fun h' => hx (h x h')) (isClosed_tsupport g)

lemma hasCompactSupport_jetNormSq {f : RealFourSpace → A} (hf : HasCompactSupport f) (k : ℕ) : HasCompactSupport (jetNormSq k f) :=
  hf.mono' fun x hx => by by_contra h; exact hx (jetNormSq_eq_zero_of_not_mem_tsupport h k)

lemma integrable_jetNormSq {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (k : ℕ) :
    Integrable (jetNormSq k f) :=
  (continuous_jetNormSq hf k).integrable_of_hasCompactSupport (hasCompactSupport_jetNormSq hs k)

lemma integralJetNormSq_univ (k : ℕ) (f : RealFourSpace → A) : integralJetNormSq Set.univ k f = ∫ x, jetNormSq k f x := by
  simp [integralJetNormSq]

lemma integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNormSq_nonneg k f x

lemma integralJetNormSq_mono {K : Set RealFourSpace} (hK : IsCompact K) {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) {j k : ℕ}
    (h : j ≤ k) : integralJetNormSq K j f ≤ integralJetNormSq K k f :=
  integral_mono_of_nonneg (ae_of_all _ fun x => jetNormSq_nonneg _ _ _)
    ((continuous_jetNormSq hf _).continuousOn.integrableOn_compact hK) (ae_of_all _ fun x => jetNormSq_mono h f x)

lemma jetNormSq_add_le {f g : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : RealFourSpace) :
    jetNormSq k (f + g) x ≤ 2 * jetNormSq k f x + 2 * jetNormSq k g x := by
  unfold jetNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [iteratedFDeriv_add_apply (contDiffAt_of_contDiff_infty hf x j) (contDiffAt_of_contDiff_infty hg x j)]
  have h1 := norm_add_le (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j g x)
  have h2 := norm_nonneg (iteratedFDeriv ℝ j (f + g) x)
  nlinarith [norm_nonneg (iteratedFDeriv ℝ j f x), norm_nonneg (iteratedFDeriv ℝ j g x),
    norm_nonneg (iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x),
    sq_nonneg (‖iteratedFDeriv ℝ j f x‖ - ‖iteratedFDeriv ℝ j g x‖)]

lemma integralJetNormSq_add_le {f g : RealFourSpace → A} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (k : ℕ) :
    integralJetNormSq Set.univ k (f + g) ≤ 2 * integralJetNormSq Set.univ k f + 2 * integralJetNormSq Set.univ k g := by
  simp only [integralJetNormSq_univ]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_jetNormSq hf hfs k).const_mul 2) ((integrable_jetNormSq hg hgs k).const_mul 2)]
  exact integral_mono_of_nonneg (ae_of_all _ fun x => jetNormSq_nonneg _ _ _)
    (((integrable_jetNormSq hf hfs k).const_mul 2).add ((integrable_jetNormSq hg hgs k).const_mul 2))
    (ae_of_all _ fun x => jetNormSq_add_le hf hg k x)

end
end FirstOrderMollifierCommutator
end MonopoleEquations
