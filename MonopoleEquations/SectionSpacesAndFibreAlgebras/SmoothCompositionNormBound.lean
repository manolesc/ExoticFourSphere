import MonopoleEquations.SectionSpacesAndFibreAlgebras.GraphCompositionJetBoundInduction
open scoped Topology ContDiff
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace GraphCompositionJetBounds

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem norm_iteratedFDeriv_le_sqrt_jetNormSq {k j : ℕ} (hj : j ≤ k) (f : RealFourSpace → A) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ √(jetNormSq k f x) := by
  have h : ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ jetNormSq k f x :=
    Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

theorem jetNormSq_le_of_forall_norm_iteratedFDeriv_le {F : RealFourSpace → A} {k : ℕ} {x : RealFourSpace} {c J : ℝ} (hJ : 0 ≤ J)
    (h : ∀ j ≤ k, ‖iteratedFDeriv ℝ j F x‖ ≤ c * √J) : jetNormSq k F x ≤ ((k + 1) * c ^ 2) * J := by
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j F x‖ ^ 2
        ≤ ∑ j ∈ Finset.range (k + 1), (c * √J) ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
          (h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 2
    _ = ((k + 1) * c ^ 2) * J := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Real.sq_sqrt hJ]; push_cast; ring

theorem one_add_sum_norm_iteratedFDeriv_le {f : RealFourSpace → A} {x : RealFourSpace} {i m : ℕ} (hi : i ≤ m) :
    1 + ∑ l ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ l f x‖ ≤
      ((m : ℝ) + 2) * √(1 + jetNormSq m f x) := by
  have hJ := jetNormSq_nonneg m f x
  have h1 : 1 ≤ √(1 + jetNormSq m f x) := Real.one_le_sqrt.2 (by linarith)
  have hl : ∀ l ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ l f x‖ ≤ √(1 + jetNormSq m f x) :=
    fun l hl => (norm_iteratedFDeriv_le_sqrt_jetNormSq (k := m) (by have := Finset.mem_range.1 hl; omega) f x).trans
      (Real.sqrt_le_sqrt (by linarith))
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have him : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : i + 1 ≤ m + 1)
  nlinarith

end GraphCompositionJetBounds

open GraphCompositionJetBounds

theorem smoothCompositionNormBound_of_flatPointwiseJetBound [Fact FlatPointwiseJetBound] : SmoothCompositionNormBound := by
  intro W _ _ _ W' _ _ _ Q _ _ _ K K' U n T m R hN hn hT hm
  obtain ⟨C0, hC0⟩ := (Fact.out : FlatPointwiseJetBound) W K K' U (m - 4) hN
  have hm4 : m - 4 + 4 = m := by omega
  have hKU : K ⊆ U := hN.subset_interior.trans (interior_subset.trans hN.subset_open)
  have hKK' : K ⊆ K' := hN.subset_interior.trans interior_subset
  obtain ⟨C, hC, hG⟩ := iteratedFDerivCompBounded_of_le (W := W) hT hN.isCompact_inner hN.isOpen hKU hm (Real.sqrt_nonneg (max C0 0 * R))
    m le_rfl W' n hn
  set D : ℝ := ((m : ℝ) + 1) * (C * ((m : ℝ) + 2)) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * (volume.real K + R), fun p hp f hf hfR => ?_⟩
  have hfn0 : 0 ≤ integralJetNormSq K' m f := integral_nonneg fun x => jetNormSq_nonneg m f x
  have hpt : ∀ x ∈ K, jetNormSq m (fun y => n (p, y, f y)) x ≤ D * (1 + jetNormSq m f x) := by
    intro x hx
    have hb : ∀ i ≤ m - 4, ‖iteratedFDeriv ℝ i f x‖ ≤ √(max C0 0 * R) := by
      intro i hi
      have h0 := hC0 f hf x hx
      rw [hm4] at h0
      refine (norm_iteratedFDeriv_le_sqrt_jetNormSq hi f x).trans (Real.sqrt_le_sqrt ?_)
      calc jetNormSq (m - 4) f x ≤ C0 * integralJetNormSq K' m f := h0
        _ ≤ max C0 0 * integralJetNormSq K' m f := mul_le_mul_of_nonneg_right (le_max_left _ _) hfn0
        _ ≤ max C0 0 * R := mul_le_mul_of_nonneg_left hfR (le_max_right _ _)
    have hJ : 0 ≤ 1 + jetNormSq m f x := by linarith [jetNormSq_nonneg m f x]
    refine jetNormSq_le_of_forall_norm_iteratedFDeriv_le hJ fun i hi => ?_
    calc ‖iteratedFDeriv ℝ i (fun y => n (p, y, f y)) x‖
        ≤ C * (1 + ∑ l ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ l f x‖) := hG p hp f hf x hx hb i hi
      _ ≤ C * (((m : ℝ) + 2) * √(1 + jetNormSq m f x)) := mul_le_mul_of_nonneg_left (one_add_sum_norm_iteratedFDeriv_le hi) hC
      _ = C * ((m : ℝ) + 2) * √(1 + jetNormSq m f x) := by ring
  have hcont : ContinuousOn (jetNormSq m f) U := continuousOn_jetNormSq hN.isOpen hf m
  have hiK : IntegrableOn (jetNormSq m f) K := (hcont.mono hKU).integrableOn_compact hN.isCompact_inner
  have hiK' : IntegrableOn (jetNormSq m f) K' := (hcont.mono hN.subset_open).integrableOn_compact hN.isCompact_outer
  have hfin : volume K < ⊤ := hN.isCompact_inner.measure_lt_top
  have h1K : IntegrableOn (fun _ : RealFourSpace => (1 : ℝ)) K := integrableOn_const hfin.ne
  have hmono : ∫ x in K, jetNormSq m f x ≤ R :=
    (setIntegral_mono_set hiK' (Filter.Eventually.of_forall fun x => jetNormSq_nonneg m f x)
      hKK'.eventuallyLE).trans hfR
  calc integralJetNormSq K m (fun y => n (p, y, f y)) = ∫ x in K, jetNormSq m (fun y => n (p, y, f y)) x := rfl
    _ ≤ ∫ x in K, D * (1 + jetNormSq m f x) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => jetNormSq_nonneg m _ x)
          ((h1K.add hiK).const_mul D) (ae_restrict_of_forall_mem hN.isCompact_inner.measurableSet hpt)
    _ = D * (volume.real K + ∫ x in K, jetNormSq m f x) := by
        rw [integral_const_mul, integral_add h1K hiK, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ D * (volume.real K + R) := mul_le_mul_of_nonneg_left (by linarith) hD0

instance instFactSmoothCompositionNormBound [Fact FlatPointwiseJetBound] : Fact SmoothCompositionNormBound := ⟨smoothCompositionNormBound_of_flatPointwiseJetBound⟩

end MonopoleEquations
