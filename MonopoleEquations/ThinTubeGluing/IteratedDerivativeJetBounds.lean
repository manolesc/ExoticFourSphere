import MonopoleEquations.ThinTubeGluing.ModelSolutionData
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations

section
variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNormSq_nonneg k f x

theorem jetNormSq_mono {k l : ℕ} (h : k ≤ l) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq k f x ≤ jetNormSq l f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => sq_nonneg _)

theorem jetNormSq_zero (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem contDiffAt_of_contDiffOn_of_isOpen {f : RealFourSpace → A} {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : RealFourSpace}
    (hx : x ∈ U) : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)

theorem continuousOn_iteratedFDeriv_of_contDiffOn {f : RealFourSpace → A} {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) hU.uniqueDiffOn).congr
    fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm

theorem continuousOn_jetNormSq {f : RealFourSpace → A} {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ContinuousOn (jetNormSq k f) U := by
  unfold jetNormSq
  exact continuousOn_finsetSum _ fun j _ => ((continuousOn_iteratedFDeriv_of_contDiffOn hU hf j).norm).pow 2

theorem integrableOn_jetNormSq {f : RealFourSpace → A} {U K : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) : IntegrableOn (jetNormSq k f) K :=
  ((continuousOn_jetNormSq hU hf k).mono hKU).integrableOn_compact hK

theorem integralJetNormSq_mono_set {f : RealFourSpace → A} {U K K' : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK' : IsCompact K') (hKU : K' ⊆ U) (h : K ⊆ K') (k : ℕ) : integralJetNormSq K k f ≤ integralJetNormSq K' k f :=
  setIntegral_mono_set (integrableOn_jetNormSq hU hf hK' hKU k) (Eventually.of_forall fun x => jetNormSq_nonneg k f x)
    h.eventuallyLE

theorem integralJetNormSq_mono_order {f : RealFourSpace → A} {U K : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U) {k l : ℕ} (h : k ≤ l) : integralJetNormSq K k f ≤ integralJetNormSq K l f :=
  integral_mono (integrableOn_jetNormSq hU hf hK hKU k) (integrableOn_jetNormSq hU hf hK hKU l) fun x => jetNormSq_mono h f x

theorem integralJetNormSq_le_add_of_subset_union {f : RealFourSpace → A} {U K K₁ K₂ : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (h₁ : K₁ ⊆ U) (h₂ : K₂ ⊆ U) (h : K ⊆ K₁ ∪ K₂) (k : ℕ) :
    integralJetNormSq K k f ≤ integralJetNormSq K₁ k f + integralJetNormSq K₂ k f := by
  have hc : IsCompact (K₁ ∪ K₂) := hK₁.union hK₂
  refine (integralJetNormSq_mono_set hU hf hc (union_subset h₁ h₂) h k).trans ?_
  have hm : MeasurableSet (K₂ \ K₁) := hK₂.isClosed.measurableSet.diff hK₁.isClosed.measurableSet
  have i1 := integrableOn_jetNormSq hU hf hK₁ h₁ k
  have i2 := integrableOn_jetNormSq hU hf hK₂ h₂ k
  unfold integralJetNormSq
  rw [← union_diff_self, setIntegral_union disjoint_sdiff_self_right hm i1 (i2.mono_set diff_subset)]
  have := setIntegral_mono_set (s := K₂ \ K₁) i2 (Eventually.of_forall fun x => jetNormSq_nonneg k f x)
    diff_subset.eventuallyLE
  linarith

theorem integralJetNormSq_congr {f g : RealFourSpace → A} {U K : Set RealFourSpace} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (h : EqOn f g U) (k : ℕ) : integralJetNormSq K k f = integralJetNormSq K k g := by
  unfold integralJetNormSq
  refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hx => ?_
  have he : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hx)) h
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]

theorem setIntegral_mono_of_isCompact {F G : RealFourSpace → ℝ} {K : Set RealFourSpace} (hK : IsCompact K) (hF : IntegrableOn F K)
    (hG : IntegrableOn G K) (h : ∀ x ∈ K, F x ≤ G x) : ∫ x in K, F x ≤ ∫ x in K, G x :=
  setIntegral_mono_on hF hG hK.isClosed.measurableSet h

end
end MonopoleEquations.UnitaryPerturbationJetBounds

namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations
section
variable {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def IteratedFDerivNormLeUpTo (f : RealFourSpace → A) (x : RealFourSpace) (n : ℕ) (a : ℝ) : Prop := ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ a

theorem IteratedFDerivNormLeUpTo.mono {f : RealFourSpace → A} {x : RealFourSpace} {n m : ℕ} {a b : ℝ} (h : IteratedFDerivNormLeUpTo f x n a) (hm : m ≤ n) (hab : a ≤ b) :
    IteratedFDerivNormLeUpTo f x m b := fun i hi => (h i (hi.trans hm)).trans hab

theorem IteratedFDerivNormLeUpTo.nonneg {f : RealFourSpace → A} {x : RealFourSpace} {n : ℕ} {a : ℝ} (h : IteratedFDerivNormLeUpTo f x n a) : 0 ≤ a :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

theorem jetNormSq_le_of_iteratedFDerivNormLeUpTo {f : RealFourSpace → A} {x : RealFourSpace} {n : ℕ} {a : ℝ} (h : IteratedFDerivNormLeUpTo f x n a) :
    jetNormSq n f x ≤ (n + 1) * a ^ 2 := by
  unfold jetNormSq
  have : ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤
      ∑ j ∈ Finset.range (n + 1), a ^ 2 := Finset.sum_le_sum fun j hj =>
    pow_le_pow_left₀ (norm_nonneg _) (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
  simpa using this

theorem iteratedFDerivNormLeUpTo_continuousLinearMap_comp (L : A →L[ℝ] B) {f : RealFourSpace → A} {x : RealFourSpace} {n : ℕ} {a : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (h : IteratedFDerivNormLeUpTo f x n a) : IteratedFDerivNormLeUpTo (fun y => L (f y)) x n (‖L‖ * a) := fun i hi =>
  (L.norm_iteratedFDeriv_comp_left (n := i) hf (mod_cast le_top)).trans
    (mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _))

theorem iteratedFDerivNormLeUpTo_sub {f g : RealFourSpace → A} {x : RealFourSpace} {n : ℕ} {a b : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (h1 : IteratedFDerivNormLeUpTo f x n a) (h2 : IteratedFDerivNormLeUpTo g x n b) :
    IteratedFDerivNormLeUpTo (fun y => f y - g y) x n (a + b) := fun i hi => by
  have := iteratedFDeriv_sub_apply (i := i) (hf.of_le (mod_cast le_top)) (hg.of_le (mod_cast le_top))
  rw [show (fun y => f y - g y) = f - g from rfl, this]
  exact (norm_sub_le _ _).trans (add_le_add (h1 i hi) (h2 i hi))

theorem iteratedFDerivNormLeUpTo_bilinear (Bl : A →L[ℝ] B →L[ℝ] D) {f : RealFourSpace → A} {g : RealFourSpace → B} {U : Set RealFourSpace} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : RealFourSpace} (hx : x ∈ U) {n : ℕ} {a b : ℝ}
    (h1 : IteratedFDerivNormLeUpTo f x n a) (h2 : IteratedFDerivNormLeUpTo g x n b) :
    IteratedFDerivNormLeUpTo (fun y => Bl (f y) (g y)) x n (‖Bl‖ * 2 ^ n * a * b) := fun i hi => by
  have ha := h1.nonneg
  have key := Bl.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hx (n := i)
    (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen i hU hx] at key
  refine key.trans ?_
  have hsum : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j f U x‖ *
      ‖iteratedFDerivWithin ℝ (i - j) g U x‖ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * a * b := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [iteratedFDerivWithin_of_isOpen j hU hx, iteratedFDerivWithin_of_isOpen (i - j) hU hx]
    have e1 := h1 j (hj'.trans hi)
    have e2 := h2 (i - j) ((Nat.sub_le i j).trans hi)
    have : (0 : ℝ) ≤ i.choose j := by positivity
    calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (i - j) g x‖
        ≤ (i.choose j : ℝ) * a * ‖iteratedFDeriv ℝ (i - j) g x‖ := by gcongr
      _ ≤ (i.choose j : ℝ) * a * b := by gcongr
  have hch : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * a * b = 2 ^ i * a * b := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    exact_mod_cast Nat.sum_range_choose i
  have h2i : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have hb : 0 ≤ b := h2.nonneg
  calc ‖Bl‖ * ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j f U x‖ *
        ‖iteratedFDerivWithin ℝ (i - j) g U x‖ ≤ ‖Bl‖ * (2 ^ i * a * b) := by
          rw [← hch]; exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ ≤ ‖Bl‖ * 2 ^ n * a * b := by
          rw [mul_assoc ‖Bl‖ (2 ^ n : ℝ), mul_assoc ‖Bl‖ (2 ^ n * a)]
          gcongr

theorem jetNormSq_comp_clm_le (L : A →L[ℝ] B) {f : RealFourSpace → A} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    jetNormSq k (fun y => L (f y)) x ≤ ‖L‖ ^ 2 * jetNormSq k f x := by
  unfold jetNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := L.norm_iteratedFDeriv_comp_left (n := j) hf (mod_cast le_top)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

theorem jetNormSq_add_le {f g : RealFourSpace → A} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    jetNormSq k (fun y => f y + g y) x ≤ 2 * jetNormSq k f x + 2 * jetNormSq k g x := by
  unfold jetNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := iteratedFDeriv_add_apply (i := i) (hf.of_le (mod_cast le_top)) (hg.of_le (mod_cast le_top))
  rw [show (fun y => f y + g y) = f + g from rfl, this]
  have h := norm_add_le (iteratedFDeriv ℝ i f x) (iteratedFDeriv ℝ i g x)
  nlinarith [norm_nonneg (iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x), norm_nonneg (iteratedFDeriv ℝ i f x),
    norm_nonneg (iteratedFDeriv ℝ i g x), sq_nonneg (‖iteratedFDeriv ℝ i f x‖ - ‖iteratedFDeriv ℝ i g x‖)]

theorem jetNormSq_sub_le {f g : RealFourSpace → A} {x : RealFourSpace} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    jetNormSq k (fun y => f y - g y) x ≤ 2 * jetNormSq k f x + 2 * jetNormSq k g x := by
  unfold jetNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := iteratedFDeriv_sub_apply (i := i) (hf.of_le (mod_cast le_top)) (hg.of_le (mod_cast le_top))
  rw [show (fun y => f y - g y) = f - g from rfl, this]
  have h := norm_sub_le (iteratedFDeriv ℝ i f x) (iteratedFDeriv ℝ i g x)
  nlinarith [norm_nonneg (iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x), norm_nonneg (iteratedFDeriv ℝ i f x),
    norm_nonneg (iteratedFDeriv ℝ i g x), sq_nonneg (‖iteratedFDeriv ℝ i f x‖ - ‖iteratedFDeriv ℝ i g x‖)]

theorem setIntegral_le_mul_add_mul_of_le {F G H : RealFourSpace → ℝ} {K : Set RealFourSpace} (hK : IsCompact K) (hF : IntegrableOn F K)
    (hG : IntegrableOn G K) (hH : IntegrableOn H K) (a b : ℝ) (h : ∀ x ∈ K, F x ≤ a * G x + b * H x) :
    ∫ x in K, F x ≤ a * (∫ x in K, G x) + b * (∫ x in K, H x) := by
  have e : a * (∫ x in K, G x) + b * (∫ x in K, H x) = ∫ x in K, (a * G x + b * H x) := by
    rw [integral_add (hG.const_mul a) (hH.const_mul b), integral_const_mul, integral_const_mul]
  rw [e]
  exact setIntegral_mono_of_isCompact hK hF ((hG.const_mul a).add (hH.const_mul b)) h

theorem setIntegral_le_mul_of_le {F G : RealFourSpace → ℝ} {K : Set RealFourSpace} (hK : IsCompact K) (hF : IntegrableOn F K)
    (hG : IntegrableOn G K) (a : ℝ) (h : ∀ x ∈ K, F x ≤ a * G x) :
    ∫ x in K, F x ≤ a * ∫ x in K, G x := by
  rw [← integral_const_mul]
  exact setIntegral_mono_of_isCompact hK hF (hG.const_mul a) h

theorem integralJetNormSq_add_le {f g : RealFourSpace → A} {U K : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    integralJetNormSq K k (fun y => f y + g y) ≤ 2 * integralJetNormSq K k f + 2 * integralJetNormSq K k g := by
  unfold integralJetNormSq; exact setIntegral_le_mul_add_mul_of_le hK (integrableOn_jetNormSq hU (hf.add hg) hK hKU k) (integrableOn_jetNormSq hU hf hK hKU k) (integrableOn_jetNormSq hU hg hK hKU k) 2 2
    fun x hx => jetNormSq_add_le (contDiffAt_of_contDiffOn_of_isOpen hU hf (hKU hx)) (contDiffAt_of_contDiffOn_of_isOpen hU hg (hKU hx)) k

theorem integralJetNormSq_sub_le {f g : RealFourSpace → A} {U K : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    integralJetNormSq K k (fun y => f y - g y) ≤ 2 * integralJetNormSq K k f + 2 * integralJetNormSq K k g := by
  unfold integralJetNormSq; exact setIntegral_le_mul_add_mul_of_le hK (integrableOn_jetNormSq hU (hf.sub hg) hK hKU k) (integrableOn_jetNormSq hU hf hK hKU k) (integrableOn_jetNormSq hU hg hK hKU k) 2 2
    fun x hx => jetNormSq_sub_le (contDiffAt_of_contDiffOn_of_isOpen hU hf (hKU hx)) (contDiffAt_of_contDiffOn_of_isOpen hU hg (hKU hx)) k

theorem integralJetNormSq_comp_clm_le (L : A →L[ℝ] B) {f : RealFourSpace → A} {U K : Set RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    integralJetNormSq K k (fun y => L (f y)) ≤ ‖L‖ ^ 2 * integralJetNormSq K k f := by
  unfold integralJetNormSq; exact setIntegral_le_mul_of_le hK (integrableOn_jetNormSq hU (L.contDiff.comp_contDiffOn hf) hK hKU k) (integrableOn_jetNormSq hU hf hK hKU k) _
    fun x hx => jetNormSq_comp_clm_le L (contDiffAt_of_contDiffOn_of_isOpen hU hf (hKU hx)) k

end
end MonopoleEquations.UnitaryPerturbationJetBounds
