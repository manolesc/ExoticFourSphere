import MonopoleEquations.SectionSpacesAndFibreAlgebras.DirectionalDerivLimits
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace DirectionalDerivIntegration

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem natCast_le_infty (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by
  simpa using (show ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
    WithTop.coe_le_coe.2 le_top)

def iteratedFDerivComponent (k : ℕ) (I : Fin (k + 1) → Fin 4) (f : RealFourSpace → W) (y : RealFourSpace) : W :=
  iteratedFDeriv ℝ k f y (fun j => standardBasisVector (I j.succ))

theorem contDiffOn_iteratedFDerivComponent {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (I : Fin (k + 1) → Fin 4) : ContDiffOn ℝ ∞ (iteratedFDerivComponent k I f) U :=
  contDiffOn_infty.2 fun n x hx =>
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => RealFourSpace) W
    (fun j => standardBasisVector (I j.succ))).contDiff.contDiffAt.comp x
    ((hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := n) (i := k)
      (by have h := natCast_le_infty (n + k); push_cast at h; exact h))).contDiffWithinAt

theorem directionalDeriv_iteratedFDerivComponent {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) (I : Fin (k + 1) → Fin 4) {y : RealFourSpace} (hy : y ∈ U) :
    directionalDeriv (iteratedFDerivComponent k I f) (standardBasisVector (I 0)) y = iteratedFDeriv ℝ (k + 1) f y (fun j => standardBasisVector (I j)) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y :=
    ((hf.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (m := 1) (i := k)
      (by simpa [add_comm] using natCast_le_infty (k + 1))).differentiableAt (by simp)
  rw [iteratedFDeriv_succ_apply_left]
  unfold directionalDeriv iteratedFDerivComponent
  rw [fderiv_continuousMultilinear_apply_const_apply hd]
  rfl

theorem continuousOn_iteratedFDeriv_apply {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    (j : ℕ) (w : Fin j → RealFourSpace) : ContinuousOn (fun x => iteratedFDeriv ℝ j f x w) U :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => RealFourSpace) W w).continuous.comp_continuousOn
    (continuousOn_iteratedFDeriv hU hf j)

end DirectionalDerivIntegration

open DirectionalDerivIntegration in
theorem flatJetIntegralClosable : FlatJetIntegralClosable := by
  intro W _ _ _ K K' U k f hN hf hC h0
  have hKsub : K ⊆ K' := hN.subset_interior.trans interior_subset
  have hjc : ∀ n j, ContinuousOn (jetNormSq j (f n)) U := fun n j => continuousOn_jetNormSq hN.isOpen (hf n) j
  have hcomp : ∀ I : Fin (k + 1) → Fin 4, Tendsto (fun n => ∫ x in K,
      ‖iteratedFDeriv ℝ (k + 1) (f n) x (fun j => standardBasisVector (I j))‖ ^ 2) atTop (𝓝 0) := by
    intro I
    have hcd := fun n => contDiffOn_iteratedFDerivComponent hN.isOpen (hf n) k I
    have key := tendsto_setIntegral_sq_norm_directionalDeriv_zero hN.isCompact_inner hN.isCompact_outer hN.isOpen hN.subset_interior hN.subset_open (fun n => iteratedFDerivComponent k I (f n)) hcd (standardBasisVector (I 0))
      ?_ ?_
    · refine key.congr' (Eventually.of_forall fun n =>
        setIntegral_congr_fun hN.isCompact_inner.measurableSet fun y hy => ?_)
      simp only [directionalDeriv_iteratedFDerivComponent hN.isOpen (hf n) k I (hN.subset_open (hKsub hy))]
    · refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) h0
      show _ ≤ ∫ x in K', jetNormSq k (f n) x
      refine integral_mono ((((hcd n).continuousOn.mono hN.subset_open).norm.pow 2).integrableOn_compact
        hN.isCompact_outer) (((hjc n k).mono hN.subset_open).integrableOn_compact hN.isCompact_outer) fun x => ?_
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_apply_standardBasisVector_le (iteratedFDeriv ℝ k (f n) x) (fun j => I j.succ)) 2).trans
        (sq_norm_iteratedFDeriv_le_jetNormSq k (f n) x)
    · intro ε hε
      obtain ⟨N, hN'⟩ := hC ε hε
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN' m hm n hn)⟩
      show _ ≤ ∫ x in K', jetNormSq (k + 1) (f m - f n) x
      have hdm := (contDiffOn_directionalDeriv hN.isOpen (hcd m) (standardBasisVector (I 0))).continuousOn
      have hdn := (contDiffOn_directionalDeriv hN.isOpen (hcd n) (standardBasisVector (I 0))).continuousOn
      have hmn : ContDiffOn ℝ ∞ (f m - f n) U := (hf m).sub (hf n)
      refine setIntegral_mono_on (((hdm.sub hdn).norm.pow 2).mono hN.subset_open |>.integrableOn_compact
        hN.isCompact_outer) (((continuousOn_jetNormSq hN.isOpen hmn (k + 1)).mono hN.subset_open).integrableOn_compact hN.isCompact_outer)
        hN.isCompact_outer.measurableSet fun y hy => ?_
      have hyU := hN.subset_open hy
      rw [directionalDeriv_iteratedFDerivComponent hN.isOpen (hf m) k I hyU, directionalDeriv_iteratedFDerivComponent hN.isOpen (hf n) k I hyU]
      have hsub : iteratedFDeriv ℝ (k + 1) (f m - f n) y =
          iteratedFDeriv ℝ (k + 1) (f m) y - iteratedFDeriv ℝ (k + 1) (f n) y := by
        rw [← iteratedFDerivWithin_of_isOpen (k + 1) hN.isOpen hyU,
          ← iteratedFDerivWithin_of_isOpen (k + 1) hN.isOpen hyU,
          ← iteratedFDerivWithin_of_isOpen (k + 1) hN.isOpen hyU]
        exact iteratedFDerivWithin_sub_apply ((hf m y hyU).of_le (natCast_le_infty _))
          ((hf n y hyU).of_le (natCast_le_infty _)) hN.isOpen.uniqueDiffOn hyU
      calc ‖iteratedFDeriv ℝ (k + 1) (f m) y (fun j => standardBasisVector (I j)) -
            iteratedFDeriv ℝ (k + 1) (f n) y (fun j => standardBasisVector (I j))‖ ^ 2
          = ‖iteratedFDeriv ℝ (k + 1) (f m - f n) y (fun j => standardBasisVector (I j))‖ ^ 2 := by
            rw [hsub]; rfl
        _ ≤ ‖iteratedFDeriv ℝ (k + 1) (f m - f n) y‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_apply_standardBasisVector_le _ I) 2
        _ ≤ jetNormSq (k + 1) (f m - f n) y := sq_norm_iteratedFDeriv_le_jetNormSq _ _ _
  have hsplit : ∀ n, integralJetNormSq K (k + 1) (f n) ≤ integralJetNormSq K' k (f n) + 4 ^ (k + 1) *
      ∑ I : Fin (k + 1) → Fin 4,
        ∫ x in K, ‖iteratedFDeriv ℝ (k + 1) (f n) x (fun j => standardBasisVector (I j))‖ ^ 2 := by
    intro n
    have hKU : K ⊆ U := hKsub.trans hN.subset_open
    have ia : IntegrableOn (jetNormSq k (f n)) K := ((hjc n k).mono hKU).integrableOn_compact hN.isCompact_inner
    have ic : ∀ I : Fin (k + 1) → Fin 4, IntegrableOn
        (fun x => ‖iteratedFDeriv ℝ (k + 1) (f n) x (fun j => standardBasisVector (I j))‖ ^ 2) K :=
      fun I => (((continuousOn_iteratedFDeriv_apply hN.isOpen (hf n) (k + 1) _).mono hKU).norm.pow 2).integrableOn_compact
        hN.isCompact_inner
    have ib : Integrable (fun x => 4 ^ (k + 1) * ∑ I : Fin (k + 1) → Fin 4,
        ‖iteratedFDeriv ℝ (k + 1) (f n) x (fun j => standardBasisVector (I j))‖ ^ 2) (volume.restrict K) :=
      (integrable_finsetSum _ fun I _ => ic I).const_mul _
    calc integralJetNormSq K (k + 1) (f n) = ∫ x in K, jetNormSq (k + 1) (f n) x := rfl
      _ ≤ ∫ x in K, (jetNormSq k (f n) x + 4 ^ (k + 1) * ∑ I : Fin (k + 1) → Fin 4,
            ‖iteratedFDeriv ℝ (k + 1) (f n) x (fun j => standardBasisVector (I j))‖ ^ 2) := by
          refine integral_mono (((hjc n (k + 1)).mono hKU).integrableOn_compact hN.isCompact_inner)
            (ia.add ib) fun x => ?_
          rw [jetNormSq_succ]; gcongr; exact sq_norm_le_sum_sq_norm_apply_basis _
      _ = (∫ x in K, jetNormSq k (f n) x) + 4 ^ (k + 1) * ∑ I : Fin (k + 1) → Fin 4,
            ∫ x in K, ‖iteratedFDeriv ℝ (k + 1) (f n) x (fun j => standardBasisVector (I j))‖ ^ 2 := by
          rw [integral_add ia ib, integral_const_mul, integral_finsetSum _ fun I _ => ic I]
      _ ≤ _ := by
          gcongr
          exact setIntegral_mono_set (((hjc n k).mono hN.subset_open).integrableOn_compact hN.isCompact_outer)
            (Eventually.of_forall fun x => jetNormSq_nonneg k (f n) x) hKsub.eventuallyLE
  refine squeeze_zero (fun n => integral_nonneg fun x => jetNormSq_nonneg _ _ _) hsplit ?_
  have := h0.add ((tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1) → Fin 4))
    fun I _ => hcomp I).const_mul ((4 : ℝ) ^ (k + 1)))
  simpa using this

instance instFactFlatJetIntegralClosable : Fact FlatJetIntegralClosable := ⟨flatJetIntegralClosable⟩

end MonopoleEquations
