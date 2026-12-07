import MonopoleEquations.ThinTubeGluing.MeanFibreDerivative
import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionNormBound
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatPointwiseJetBound
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalJetEstimates
open scoped ContDiff Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearCompositionEstimate

theorem jetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) :
    0 ≤ jetNormSq k f x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) :
    0 ≤ integralJetNormSq K k f := integral_nonneg fun x => jetNormSq_nonneg k f x

theorem integralJetNormSq_congr_of_eqOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {K V : Set RealFourSpace} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) {f g : RealFourSpace → A} (h : EqOn f g V) (k : ℕ) : integralJetNormSq K k f = integralJetNormSq K k g := by
  unfold integralJetNormSq
  refine setIntegral_congr_fun hK.isClosed.measurableSet fun x hx => ?_
  have he : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hV.mem_nhds (hKV hx)) h
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem integrableOn_jetNormSq [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (k : ℕ) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) : IntegrableOn (jetNormSq k f) K := by
  have h := ((Fact.out : LocalJetEstimates) W W W K U k hK hU hKU).2.2.2.2 f f hf hf
  exact (h.1.mono hKU).integrableOn_compact hK

theorem integralJetNormSq_mono_set [Fact LocalJetEstimates] {L K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hLK : L ⊆ K) (k : ℕ) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) : integralJetNormSq L k f ≤ integralJetNormSq K k f :=
  setIntegral_mono_set (integrableOn_jetNormSq hK hU hKU k hf)
    (Filter.Eventually.of_forall fun x => jetNormSq_nonneg k f x) (Filter.Eventually.of_forall hLK)

theorem integralJetNormSq_mono_order [Fact LocalJetEstimates] {K U : Set RealFourSpace} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {j k : ℕ} (hjk : j ≤ k) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) : integralJetNormSq K j f ≤ integralJetNormSq K k f := by
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => jetNormSq_nonneg j f x)
    (integrableOn_jetNormSq hK hU hKU k hf) (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hjk))
    fun _ _ _ => sq_nonneg _

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

abbrev ContinuousLinearMapCoordSpace (W V : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (W →L[ℝ] V)))

def coordSpaceEval (W V : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    W →L[ℝ] ContinuousLinearMapCoordSpace W V →L[ℝ] V :=
  ((toEuclidean (E := W →L[ℝ] V)).symm.toContinuousLinearMap).flip

theorem coordSpaceEval_apply (w : W) (A : W →L[ℝ] V) : coordSpaceEval W V w (toEuclidean A) = A w := by
  simp [coordSpaceEval]

theorem integralJetNormSq_comp_le_linear [Fact JetNormProductEstimate] {K L K' U : Set RealFourSpace} {k : ℕ} (R : ℝ) (N : RealFourSpace × W → V)
    (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) (h0 : ∀ x ∈ U, N (x, 0) = 0) (h1 : CompactNesting K L U)
    (h2 : CompactNesting L K' U) (hk : 8 ≤ k) : ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U →
      integralJetNormSq K' k f ≤ R → integralJetNormSq K k (fun x => N (x, f x)) ≤ C * integralJetNormSq K' k f := by
  obtain ⟨hM, hid, -⟩ := contDiffOn_meanFibreDeriv_and_expansion h1.isOpen hN
  set M' : RealFourSpace × W → ContinuousLinearMapCoordSpace W V := fun p => toEuclidean (meanFibreDeriv N p) with hM'def
  have hM' : ContDiffOn ℝ ∞ M' (U ×ˢ univ) := (toEuclidean (E := W →L[ℝ] V)).contDiff.comp_contDiffOn hM
  have hQ : ContDiffOn ℝ ∞ (fun q : ℝ × RealFourSpace × W => M' q.2) (univ ×ˢ U ×ˢ univ) :=
    hM'.comp contDiff_snd.contDiffOn fun q hq => hq.2
  obtain ⟨C2, hC2⟩ := (Fact.out : SmoothCompositionNormBound) W (ContinuousLinearMapCoordSpace W V) ℝ L K' U (fun q => M' q.2) {0} k R h2 hQ
    isCompact_singleton hk
  obtain ⟨CA, hCA, hA⟩ := (Fact.out : JetNormProductEstimate) W (ContinuousLinearMapCoordSpace W V) V K L U k (fun _ => coordSpaceEval W V) h1 hk
    contDiffOn_const
  refine ⟨CA * max C2 0, mul_nonneg hCA (le_max_right _ _), fun f hf hR => ?_⟩
  have hg : ContDiffOn ℝ ∞ (fun x => M' (x, f x)) U :=
    hM'.comp (contDiffOn_id.prodMk hf) fun x hx => ⟨hx, mem_univ _⟩
  have heq : integralJetNormSq K k (fun x => N (x, f x)) = integralJetNormSq K k (fun x => coordSpaceEval W V (f x) (M' (x, f x))) := by
    refine integralJetNormSq_congr_of_eqOn h1.isCompact_inner h1.isOpen (h1.subset_interior.trans interior_subset |>.trans h1.subset_open) (fun x hx => ?_) k
    simp only [hM'def, coordSpaceEval_apply]
    rw [hid x hx (f x), h0 x hx, zero_add]
  have hfL : integralJetNormSq L k f ≤ integralJetNormSq K' k f := integralJetNormSq_mono_set h2.isCompact_outer h2.isOpen h2.subset_open (h2.subset_interior.trans interior_subset) k hf
  have hgL : integralJetNormSq L k (fun x => M' (x, f x)) ≤ max C2 0 :=
    (hC2 0 (mem_singleton _) f hf hR).trans (le_max_left _ _)
  rw [heq]
  calc integralJetNormSq K k (fun x => coordSpaceEval W V (f x) (M' (x, f x)))
      ≤ CA * integralJetNormSq L k f * integralJetNormSq L k (fun x => M' (x, f x)) := hA f _ hf hg
    _ ≤ CA * integralJetNormSq K' k f * max C2 0 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfL hCA) hgL (integralJetNormSq_nonneg _ _ _) (mul_nonneg hCA (integralJetNormSq_nonneg _ _ _))
    _ = CA * max C2 0 * integralJetNormSq K' k f := by ring

theorem integralJetNormSq_comp_le_sq [Fact JetNormProductEstimate] {K L L' K' U : Set RealFourSpace} {k : ℕ} (R : ℝ) (N : RealFourSpace × W → V)
    (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) (h0 : ∀ x ∈ U, N (x, 0) = 0)
    (hd : ∀ x ∈ U, fderiv ℝ (fun w => N (x, w)) 0 = 0) (h1 : CompactNesting K L U)
    (h2 : CompactNesting L L' U) (h3 : CompactNesting L' K' U) (hk : 8 ≤ k) : ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → W,
      ContDiffOn ℝ ∞ f U → integralJetNormSq K' k f ≤ R → integralJetNormSq K k (fun x => N (x, f x)) ≤ C * integralJetNormSq K' k f ^ 2 := by
  obtain ⟨hM, hid, hM0⟩ := contDiffOn_meanFibreDeriv_and_expansion h1.isOpen hN
  set M' : RealFourSpace × W → ContinuousLinearMapCoordSpace W V := fun p => toEuclidean (meanFibreDeriv N p) with hM'def
  have hM' : ContDiffOn ℝ ∞ M' (U ×ˢ univ) := (toEuclidean (E := W →L[ℝ] V)).contDiff.comp_contDiffOn hM
  have hM'0 : ∀ x ∈ U, M' (x, 0) = 0 := fun x hx => by
    simp only [hM'def, hM0 x hx, hd x hx, map_zero]
  obtain ⟨C3, hC3, hL⟩ := integralJetNormSq_comp_le_linear R M' hM' hM'0 h2 h3 hk
  obtain ⟨CA, hCA, hA⟩ := (Fact.out : JetNormProductEstimate) W (ContinuousLinearMapCoordSpace W V) V K L U k (fun _ => coordSpaceEval W V) h1 hk
    contDiffOn_const
  refine ⟨CA * C3, mul_nonneg hCA hC3, fun f hf hR => ?_⟩
  have hg : ContDiffOn ℝ ∞ (fun x => M' (x, f x)) U :=
    hM'.comp (contDiffOn_id.prodMk hf) fun x hx => ⟨hx, mem_univ _⟩
  have heq : integralJetNormSq K k (fun x => N (x, f x)) = integralJetNormSq K k (fun x => coordSpaceEval W V (f x) (M' (x, f x))) := by
    refine integralJetNormSq_congr_of_eqOn h1.isCompact_inner h1.isOpen (h1.subset_interior.trans interior_subset |>.trans h1.subset_open) (fun x hx => ?_) k
    simp only [hM'def, coordSpaceEval_apply]
    rw [hid x hx (f x), h0 x hx, zero_add]
  have hK'L : L ⊆ K' := h2.subset_interior.trans interior_subset |>.trans h3.subset_interior |>.trans interior_subset
  have hfL : integralJetNormSq L k f ≤ integralJetNormSq K' k f := integralJetNormSq_mono_set h3.isCompact_outer h3.isOpen h3.subset_open hK'L k hf
  have hgL := hL f hf hR
  rw [heq]
  calc integralJetNormSq K k (fun x => coordSpaceEval W V (f x) (M' (x, f x)))
      ≤ CA * integralJetNormSq L k f * integralJetNormSq L k (fun x => M' (x, f x)) := hA f _ hf hg
    _ ≤ CA * integralJetNormSq K' k f * (C3 * integralJetNormSq K' k f) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfL hCA) hgL (integralJetNormSq_nonneg _ _ _) (mul_nonneg hCA (integralJetNormSq_nonneg _ _ _))
    _ = CA * C3 * integralJetNormSq K' k f ^ 2 := by ring

end NonlinearCompositionEstimate
end MonopoleEquations
