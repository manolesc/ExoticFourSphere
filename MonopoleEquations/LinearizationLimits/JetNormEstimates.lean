import MonopoleEquations.LinearizationLimits.OrthogonalProjectionEllipticHypotheses
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorJetEstimates

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_iteratedFDeriv_le_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ jetNormSq k f x :=
  Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem le_sqrt_of_sq_le {a y : ℝ} (h : a ^ 2 ≤ y) : a ≤ √y :=
  (le_abs_self a).trans (Real.abs_le_sqrt h)

theorem norm_iteratedFDeriv_le_sqrt_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ √(jetNormSq k f x) :=
  le_sqrt_of_sq_le (sq_norm_iteratedFDeriv_le_jetNormSq hj f x)

theorem jetNormSq_mono {k l : ℕ} (h : k ≤ l) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq k f x ≤ jetNormSq l f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => sq_nonneg _)

theorem jetNormSq_le_of_forall_norm_iteratedFDeriv_le {F : RealFourSpace → A} {k : ℕ} {x : RealFourSpace} {c J : ℝ} (hJ : 0 ≤ J)
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j F x‖ ≤ c * √J) : jetNormSq k F x ≤ ((k + 1) * c ^ 2) * J := by
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j F x‖ ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), (c * √J) ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
          (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = ((k + 1) * c ^ 2) * J := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hJ]; push_cast; ring

theorem iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) (n : ℕ) (f : RealFourSpace → A) :
    iteratedFDerivWithin ℝ n f U x = iteratedFDeriv ℝ n f x :=
  iteratedFDerivWithin_of_isOpen n hU hx

theorem continuousOn_iteratedFDeriv_of_contDiffOn {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) hU.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx j f).symm

theorem continuousOn_jetNormSq {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) : ContinuousOn (jetNormSq k f) U := by
  show ContinuousOn (fun x => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2) U
  exact continuousOn_finsetSum _ fun j _ => ((continuousOn_iteratedFDeriv_of_contDiffOn hU hf j).norm).pow 2

theorem norm_iteratedFDeriv_clm_apply_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U)
    {f : RealFourSpace → B →L[ℝ] A} {g : RealFourSpace → B} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y (g y)) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have := norm_iteratedFDerivWithin_clm_apply hf hg hU.uniqueDiffOn hx (n := n) (mod_cast le_top)
  simp only [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx] at this
  exact this

theorem norm_iteratedFDeriv_add_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) {f g : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f + g) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n (f + g), ← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n f, ← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n g,
    iteratedFDerivWithin_add_apply ((hf x hx).of_le (mod_cast le_top))
      ((hg x hx).of_le (mod_cast le_top)) hU.uniqueDiffOn hx]
  exact norm_add_le _ _

theorem sum_choose_mul_le_two_pow_mul {n : ℕ} {t : ℕ → ℝ} {X : ℝ} (ht : ∀ i ≤ n, t i ≤ X) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * t i ≤ 2 ^ n * X := by
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * X := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (ht i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
            (Nat.cast_nonneg _)
    _ = 2 ^ n * X := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose n

theorem contDiffOn_fderiv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
  hf.fderiv_of_isOpen hU (by simp)

theorem exists_smooth_cutoff_eq_one_nhdsSet {K L : Set RealFourSpace} (hK : IsCompact K) (h : K ⊆ interior L) :
    ∃ χ : RealFourSpace → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ (∀ x ∉ L, χ x = 0) := by
  obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (modelWithCornersSelf ℝ RealFourSpace)
    (n := (⊤ : ℕ∞)) hK.isClosed h
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, h1, h0⟩

theorem jetNormSq_congr_of_eventuallyEq {k : ℕ} {f g : RealFourSpace → A} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) : jetNormSq k f x = jetNormSq k g x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem jetNormSq_succ (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) :
    jetNormSq (k + 1) f x = ‖f x‖ ^ 2 + jetNormSq k (fderiv ℝ f) x := by
  unfold jetNormSq
  rw [Finset.sum_range_succ', add_comm]
  simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_fderiv]

theorem jetNormSq_fderiv_le_succ (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq k (fderiv ℝ f) x ≤ jetNormSq (k + 1) f x := by
  rw [jetNormSq_succ]; exact le_add_of_nonneg_left (sq_nonneg _)

theorem jetNormSq_zero (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq]

theorem jetNormSq_const_zero (k : ℕ) (x : RealFourSpace) : jetNormSq k (fun _ : RealFourSpace => (0 : A)) x = 0 := by
  simp [jetNormSq, iteratedFDeriv_fun_zero]

theorem exists_bound_jetNormSq_on_compact {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : ∃ M, 0 ≤ M ∧ ∀ x ∈ K, jetNormSq k f x ≤ M := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((continuousOn_jetNormSq hU hf k).mono hKU)
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    ((le_abs_self _).trans (hC x hx)).trans (le_max_left _ _)⟩

theorem jetNormSq_add_le {U : Set RealFourSpace} (hU : IsOpen U) (k : ℕ) {f g : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {x : RealFourSpace} (hx : x ∈ U) :
    jetNormSq k (fun y => f y + g y) x ≤ 2 * jetNormSq k f x + 2 * jetNormSq k g x := by
  unfold jetNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := norm_iteratedFDeriv_add_le hU hx hf hg j
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine le_trans h2 ?_
  nlinarith [sq_nonneg (‖iteratedFDeriv ℝ j f x‖ - ‖iteratedFDeriv ℝ j g x‖)]

def productRuleConstant (k : ℕ) : ℝ := (k + 1) * (2 ^ k) ^ 2
theorem productRuleConstant_nonneg (k : ℕ) : 0 ≤ productRuleConstant k := by unfold productRuleConstant; positivity

theorem jetNormSq_clm_apply_le {U : Set RealFourSpace} (hU : IsOpen U) (k : ℕ) {b : RealFourSpace → A →L[ℝ] B} {f : RealFourSpace → A}
    (hb : ContDiffOn ℝ ∞ b U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace} (hx : x ∈ U) :
    jetNormSq k (fun y => b y (f y)) x ≤ productRuleConstant k * jetNormSq k b x * jetNormSq k f x := by
  have hs := Real.sqrt_nonneg (jetNormSq k f x)
  have hM := Real.sqrt_nonneg (jetNormSq k b x)
  have := jetNormSq_le_of_forall_norm_iteratedFDeriv_le (F := fun y => b y (f y)) (k := k) (x := x) (c := 2 ^ k * √(jetNormSq k b x))
    (jetNormSq_nonneg k f x) fun j hj => by
    calc _ ≤ _ := norm_iteratedFDeriv_clm_apply_le hU hx hb hf j
      _ = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i b x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖) := by simp_rw [mul_assoc]
      _ ≤ 2 ^ j * (√(jetNormSq k b x) * √(jetNormSq k f x)) := sum_choose_mul_le_two_pow_mul fun i hi =>
          mul_le_mul (norm_iteratedFDeriv_le_sqrt_jetNormSq (hi.trans hj) b x) (norm_iteratedFDeriv_le_sqrt_jetNormSq (by omega) f x)
            (norm_nonneg _) hM
      _ ≤ 2 ^ k * √(jetNormSq k b x) * √(jetNormSq k f x) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hj) hM) hs
  rw [mul_pow, Real.sq_sqrt (jetNormSq_nonneg _ _ _)] at this
  refine this.trans_eq ?_
  unfold productRuleConstant; ring

theorem exists_const_jetNormSq_clm_apply_le {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (k : ℕ)
    {b : RealFourSpace → A →L[ℝ] B} (hb : ContDiffOn ℝ ∞ b U) : ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → A, ContDiffOn ℝ ∞ f U →
      ∀ x ∈ K, jetNormSq k (fun y => b y (f y)) x ≤ C * jetNormSq k f x := by
  obtain ⟨M, hM, h⟩ := exists_bound_jetNormSq_on_compact hK hU hKU hb k
  refine ⟨productRuleConstant k * M, mul_nonneg (productRuleConstant_nonneg k) hM, fun f hf x hx => (jetNormSq_clm_apply_le hU k hb hf (hKU hx)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x hx) (productRuleConstant_nonneg k)) (jetNormSq_nonneg _ _ _)

theorem integrableOn_jetNormSq {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : IntegrableOn (jetNormSq k f) K :=
  ((continuousOn_jetNormSq hU hf k).mono hKU).integrableOn_compact hK

theorem setIntegral_mono_of_nonneg {K : Set RealFourSpace} (hK : IsCompact K) {g h : RealFourSpace → ℝ} (hg : ∀ x ∈ K, 0 ≤ g x)
    (hh : IntegrableOn h K) (hgh : ∀ x ∈ K, g x ≤ h x) : ∫ x in K, g x ≤ ∫ x in K, h x :=
  integral_mono_of_nonneg (ae_restrict_of_forall_mem hK.isClosed.measurableSet hg) hh
    (ae_restrict_of_forall_mem hK.isClosed.measurableSet hgh)

theorem integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNormSq_nonneg k f x

theorem integralJetNormSq_mono {K K' U : Set RealFourSpace} (hK' : IsCompact K') (hU : IsOpen U) (hKU : K' ⊆ U) (hKK : K ⊆ K')
    {k k' : ℕ} (hk : k ≤ k') {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) : integralJetNormSq K k f ≤ integralJetNormSq K' k' f :=
  (setIntegral_mono_set (integrableOn_jetNormSq hK' hU hKU hf k) (Eventually.of_forall fun x => jetNormSq_nonneg k f x)
    (Eventually.of_forall hKK)).trans
    (setIntegral_mono_of_nonneg hK' (fun x _ => jetNormSq_nonneg k f x) (integrableOn_jetNormSq hK' hU hKU hf k') fun x _ => jetNormSq_mono hk f x)

theorem integralJetNormSq_congr {K : Set RealFourSpace} (hK : IsCompact K) {k : ℕ} {f g : RealFourSpace → A}
    (h : ∀ x ∈ K, f =ᶠ[𝓝 x] g) : integralJetNormSq K k f = integralJetNormSq K k g :=
  setIntegral_congr_fun hK.isClosed.measurableSet fun x hx => jetNormSq_congr_of_eventuallyEq (h x hx)

theorem integralJetNormSq_zero (K : Set RealFourSpace) (f : RealFourSpace → A) : integralJetNormSq K 0 f = ∫ x in K, ‖f x‖ ^ 2 := by
  unfold integralJetNormSq; simp_rw [jetNormSq_zero]

theorem integralJetNormSq_le_volume_mul {K : Set RealFourSpace} (hK : IsCompact K) {k : ℕ} {f : RealFourSpace → A} {M : ℝ}
    (h : ∀ x ∈ K, jetNormSq k f x ≤ M) : integralJetNormSq K k f ≤ volume.real K * M := by
  refine (setIntegral_mono_of_nonneg hK (fun x _ => jetNormSq_nonneg k f x)
    (continuousOn_const.integrableOn_compact hK) h).trans_eq ?_
  simp

theorem integralJetNormSq_eq_of_support_subset {K K' : Set RealFourSpace} (hK : IsCompact K) (hK' : IsCompact K') (hKK : K ⊆ K') (k : ℕ) {f : RealFourSpace → A}
    (h : ∀ x ∉ K, f x = 0) : integralJetNormSq K' k f = integralJetNormSq K k f := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK'.isClosed.measurableSet hKK fun x hx => ?_
  rw [jetNormSq_congr_of_eventuallyEq (g := fun _ => 0), jetNormSq_const_zero]
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx.2] with y hy using h y hy

theorem setIntegral_le_add_add_of_le {K : Set RealFourSpace} (hK : IsCompact K) {h F G H : RealFourSpace → ℝ} (a c d : ℝ) (h0 : ∀ x ∈ K, 0 ≤ h x)
    (hF : IntegrableOn F K) (hG : IntegrableOn G K) (hH : IntegrableOn H K)
    (hle : ∀ x ∈ K, h x ≤ a * F x + c * G x + d * H x) :
    ∫ x in K, h x ≤ a * (∫ x in K, F x) + c * (∫ x in K, G x) + d * (∫ x in K, H x) := by
  refine (setIntegral_mono_of_nonneg hK h0 (((hF.const_mul a).add (hG.const_mul c)).add (hH.const_mul d)) hle).trans_eq ?_
  simp only [Pi.add_apply]
  have h1 : Integrable (fun x => a * F x + c * G x) (volume.restrict K) := (hF.const_mul a).add (hG.const_mul c)
  rw [integral_add h1 (hH.const_mul d), integral_add (hF.const_mul a) (hG.const_mul c), integral_const_mul,
    integral_const_mul, integral_const_mul]

end FirstOrderOperatorJetEstimates
end MonopoleEquations
