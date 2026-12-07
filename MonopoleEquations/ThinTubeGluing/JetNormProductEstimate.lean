import MonopoleEquations.ThinTubeGluing.AnalyticEstimateStatements
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalJetEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatPointwiseJetBound
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace JetNormMonotonicity

theorem jetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : RealFourSpace → A)
    (x : RealFourSpace) : 0 ≤ jetNormSq k f x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set RealFourSpace) (k : ℕ)
    (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f := integral_nonneg fun x => jetNormSq_nonneg k f x

theorem jetNormSq_mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {i j : ℕ} (h : i ≤ j)
    (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq i f x ≤ jetNormSq j f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
    fun _ _ _ => sq_nonneg _

theorem integralJetNormSq_mono_set {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {K K' : Set RealFourSpace} (k : ℕ)
    (f : RealFourSpace → A) (hK' : IsCompact K') (hKK : K ⊆ K') (hc : ContinuousOn (jetNormSq k f) K') :
    integralJetNormSq K k f ≤ integralJetNormSq K' k f :=
  setIntegral_mono_set (hc.integrableOn_compact hK')
    (Eventually.of_forall fun x => jetNormSq_nonneg k f x) hKK.eventuallyLE

theorem exists_jetNormSq_le_mul_integralJetNormSq [Fact FlatPointwiseJetBound] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {K K' U : Set RealFourSpace} (hN : CompactNesting K K' U) {k : ℕ} (hk : 4 ≤ k) :
    ∃ A, 0 ≤ A ∧ ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U → ∀ x ∈ K, jetNormSq (k - 4) f x ≤ A * integralJetNormSq K' k f := by
  obtain ⟨C, hC⟩ := (Fact.out : FlatPointwiseJetBound) W K K' U (k - 4) hN
  refine ⟨max C 0, le_max_right _ _, fun f hf x hx => ?_⟩
  have h := hC f hf x hx
  rw [Nat.sub_add_cancel hk] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (integralJetNormSq_nonneg _ _ _))

end JetNormMonotonicity

open JetNormMonotonicity in
theorem jetNormProductEstimate_holds [Fact LocalJetEstimates] [Fact FlatPointwiseJetBound] : JetNormProductEstimate := by
  intro W _ _ _ W' _ _ _ W'' _ _ _ K K' U k b hN hk hb
  have hKK' : K ⊆ K' := hN.subset_interior.trans interior_subset
  have hKU : K ⊆ U := hKK'.trans hN.subset_open
  obtain ⟨Cb, hCb⟩ := ((Fact.out : LocalJetEstimates) W W' W'' K U k hN.isCompact_inner hN.isOpen hKU).2.2.1 b hb
  obtain ⟨A, hA0, hA⟩ := exists_jetNormSq_le_mul_integralJetNormSq (W := W) hN (show 4 ≤ k by omega)
  obtain ⟨B, hB0, hB⟩ := exists_jetNormSq_le_mul_integralJetNormSq (W := W') hN (show 4 ≤ k by omega)
  set D := max Cb 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  refine ⟨D * (k + 1) * (A + B), by positivity, fun f g hf hg => ?_⟩
  have cf : ContinuousOn (jetNormSq k f) U :=
    ((Fact.out : LocalJetEstimates) W W W K U k hN.isCompact_inner hN.isOpen hKU).2.2.2.2 f f hf hf |>.1
  have cg : ContinuousOn (jetNormSq k g) U :=
    ((Fact.out : LocalJetEstimates) W' W' W' K U k hN.isCompact_inner hN.isOpen hKU).2.2.2.2 g g hg hg |>.1
  set F := integralJetNormSq K' k f
  set G := integralJetNormSq K' k g
  have hF0 : 0 ≤ F := integralJetNormSq_nonneg _ _ _
  have hG0 : 0 ≤ G := integralJetNormSq_nonneg _ _ _
  have hpt : ∀ x ∈ K, jetNormSq k (fun x => b x (f x) (g x)) x ≤
      D * (k + 1) * (A * F * jetNormSq k g x + B * G * jetNormSq k f x) := by
    intro x hx
    have h1 := hCb f g hf hg x hx
    have hS : ∑ i ∈ Finset.range (k + 1), jetNormSq i f x * jetNormSq (k - i) g x ≤
        ∑ _i ∈ Finset.range (k + 1), (A * F * jetNormSq k g x + B * G * jetNormSq k f x) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have e1 := jetNormSq_nonneg i f x
      have e2 := jetNormSq_nonneg (k - i) g x
      have e3 := jetNormSq_nonneg k g x
      have e4 := jetNormSq_nonneg k f x
      by_cases hik : i ≤ k - 4
      · have a1 : jetNormSq i f x ≤ A * F := (jetNormSq_mono hik f x).trans (hA f hf x hx)
        have a2 : jetNormSq (k - i) g x ≤ jetNormSq k g x := jetNormSq_mono (by omega) g x
        have : jetNormSq i f x * jetNormSq (k - i) g x ≤ A * F * jetNormSq k g x :=
          mul_le_mul a1 a2 e2 (by positivity)
        nlinarith [mul_nonneg (mul_nonneg hB0 hG0) e4]
      · have a1 : jetNormSq (k - i) g x ≤ B * G := (jetNormSq_mono (by omega) g x).trans (hB g hg x hx)
        have a2 : jetNormSq i f x ≤ jetNormSq k f x := jetNormSq_mono hi' f x
        have : jetNormSq i f x * jetNormSq (k - i) g x ≤ B * G * jetNormSq k f x := by
          rw [mul_comm (B * G)]; exact mul_le_mul a2 a1 e2 e4
        nlinarith [mul_nonneg (mul_nonneg hA0 hF0) e3]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hS
    have hS0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), jetNormSq i f x * jetNormSq (k - i) g x :=
      Finset.sum_nonneg fun i _ => mul_nonneg (jetNormSq_nonneg _ _ _) (jetNormSq_nonneg _ _ _)
    calc _ ≤ Cb * _ := h1
      _ ≤ D * ∑ i ∈ Finset.range (k + 1), jetNormSq i f x * jetNormSq (k - i) g x :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ D * (((k + 1 : ℕ) : ℝ) * (A * F * jetNormSq k g x + B * G * jetNormSq k f x)) :=
          mul_le_mul_of_nonneg_left hS hD0
      _ = _ := by push_cast; ring
  have igf : IntegrableOn (jetNormSq k f) K := (cf.mono hKU).integrableOn_compact hN.isCompact_inner
  have igg : IntegrableOn (jetNormSq k g) K := (cg.mono hKU).integrableOn_compact hN.isCompact_inner
  have hI : integralJetNormSq K k (fun x => b x (f x) (g x)) ≤
      D * (k + 1) * (A * F * integralJetNormSq K k g + B * G * integralJetNormSq K k f) := by
    unfold integralJetNormSq
    have hint : Integrable (fun x => D * (k + 1) * (A * F * jetNormSq k g x + B * G * jetNormSq k f x))
        (volume.restrict K) := ((igg.const_mul (A * F)).add (igf.const_mul (B * G))).const_mul _
    calc _ ≤ ∫ x in K, D * (k + 1) * (A * F * jetNormSq k g x + B * G * jetNormSq k f x) :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => jetNormSq_nonneg _ _ _) hint
            (ae_restrict_of_forall_mem hN.isCompact_inner.measurableSet hpt)
      _ = _ := by
          rw [integral_const_mul, integral_add (igg.const_mul _) (igf.const_mul _),
            integral_const_mul, integral_const_mul]
  have hg' : integralJetNormSq K k g ≤ G := integralJetNormSq_mono_set k g hN.isCompact_outer hKK' (cg.mono hN.subset_open)
  have hf' : integralJetNormSq K k f ≤ F := integralJetNormSq_mono_set k f hN.isCompact_outer hKK' (cf.mono hN.subset_open)
  calc _ ≤ _ := hI
    _ ≤ D * (k + 1) * (A * F * G + B * G * F) := by
        gcongr
    _ = _ := by ring

instance instFactJetNormProductEstimate [Fact LocalJetEstimates] [Fact FlatPointwiseJetBound] : Fact JetNormProductEstimate :=
  ⟨jetNormProductEstimate_holds⟩

end MonopoleEquations
