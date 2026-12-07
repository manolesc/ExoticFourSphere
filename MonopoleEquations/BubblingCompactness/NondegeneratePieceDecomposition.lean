import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
import MonopoleEquations.BubblingCompactness.SignedPreimageCount
open scoped ContDiff Topology ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedPreimageCount

variable {Ω K : Set RealFourSpace} {G : RealFourSpace → RealFourSpace}

theorem exists_isOpen_injOn_fderiv_det_sign (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (x : RealFourSpace) :
    ∃ U : Set RealFourSpace, ∃ σ : ℝ, IsOpen U ∧ U ⊆ Ω ∧ InjOn G U ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ z ∈ U, (fderiv ℝ G z).det = σ * |(fderiv ℝ G z).det|) ∧
      (x ∈ Ω → (fderiv ℝ G x).det ≠ 0 → x ∈ U) := by
  by_cases hx : x ∈ Ω ∧ (fderiv ℝ G x).det ≠ 0
  swap
  · refine ⟨∅, 1, isOpen_empty, empty_subset _, injOn_empty _, Or.inl rfl, by simp, ?_⟩
    intro h1 h2
    exact absurd ⟨h1, h2⟩ hx
  obtain ⟨hxΩ, hdet⟩ := hx
  have hGx : ContDiffAt ℝ ∞ G x := hG.contDiffAt (hΩ.mem_nhds hxΩ)
  set f' := (fderiv ℝ G x).toContinuousLinearEquivOfDetNeZero hdet
  have hf' : HasFDerivAt G (f' : RealFourSpace →L[ℝ] RealFourSpace) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hGx.differentiableAt (by simp)).hasFDerivAt
  set PH := hGx.toOpenPartialHomeomorph G hf' (by simp)
  have hcont : ContinuousOn (fun z => (fderiv ℝ G z).det) Ω :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hG.continuousOn_fderiv_of_isOpen hΩ (by simp))
  set σ : ℝ := if 0 < (fderiv ℝ G x).det then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    rw [hσdef]; split_ifs <;> simp
  set V := Ω ∩ (fun z => σ * (fderiv ℝ G z).det) ⁻¹' Ioi 0
  have hV : IsOpen V := (continuousOn_const.mul hcont).isOpen_inter_preimage hΩ isOpen_Ioi
  refine ⟨PH.source ∩ V, σ, PH.open_source.inter hV, fun z hz => hz.2.1, ?_, hσ, ?_, ?_⟩
  · have := PH.injOn.mono (inter_subset_left (t := V))
    simpa [PH] using this
  · rintro z ⟨-, -, hz⟩
    simp only [mem_preimage, mem_Ioi] at hz
    rcases hσ with h | h <;> rw [h] at hz ⊢
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  · intro _ _
    refine ⟨hGx.mem_toOpenPartialHomeomorph_source hf' _, hxΩ, ?_⟩
    simp only [mem_preimage, mem_Ioi, hσdef]
    split_ifs with h
    · linarith
    · have : (fderiv ℝ G x).det < 0 := lt_of_le_of_ne (not_lt.1 h) hdet
      linarith

theorem exists_open_cover_injOn_fderiv_det_sign (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hG : ContDiffOn ℝ ∞ G Ω) :
    ∃ T : ℕ → Set RealFourSpace, ∃ σ : ℕ → ℝ, (∀ n, IsOpen (T n) ∧ T n ⊆ Ω ∧ InjOn G (T n) ∧
      (σ n = 1 ∨ σ n = -1) ∧ ∀ z ∈ T n, (fderiv ℝ G z).det = σ n * |(fderiv ℝ G z).det|) ∧
      {x | x ∈ K ∧ (fderiv ℝ G x).det ≠ 0} ⊆ ⋃ n, T n := by
  choose U σ hU using exists_isOpen_injOn_fderiv_det_sign hΩ hG
  obtain ⟨t, -, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := {x | x ∈ K ∧ (fderiv ℝ G x).det ≠ 0}) (f := U) (fun x hx =>
      mem_nhdsWithin_of_mem_nhds ((hU x).1.mem_nhds ((hU x).2.2.2.2.2 (hKΩ hx.1) hx.2)))
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 htc
  refine ⟨fun n => U (f n), fun n => σ (f n), fun n => ⟨(hU _).1, (hU _).2.1, (hU _).2.2.1,
    (hU _).2.2.2.1, (hU _).2.2.2.2.1⟩, ?_⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  obtain ⟨n, rfl⟩ := hf hx
  exact mem_iUnion.2 ⟨n, hyx⟩

def nondegeneratePiece (K : Set RealFourSpace) (G : RealFourSpace → RealFourSpace) (T : ℕ → Set RealFourSpace) (n : ℕ) : Set RealFourSpace :=
  {x | x ∈ K ∧ (fderiv ℝ G x).det ≠ 0} ∩ disjointed T n

theorem measurableSet_fderiv_det_ne_zero (hK : IsCompact K) : MeasurableSet {x | x ∈ K ∧ (fderiv ℝ G x).det ≠ 0} :=
  hK.isClosed.measurableSet.inter
    ((ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ G))
      (measurableSet_singleton 0).compl)

theorem measurableSet_nondegeneratePiece {T : ℕ → Set RealFourSpace} (hK : IsCompact K) (hT : ∀ n, IsOpen (T n)) (n : ℕ) :
    MeasurableSet (nondegeneratePiece K G T n) :=
  (measurableSet_fderiv_det_ne_zero hK).inter (MeasurableSet.disjointed (fun m => (hT m).measurableSet) n)

theorem nondegeneratePiece_subset {T : ℕ → Set RealFourSpace} (n : ℕ) : nondegeneratePiece K G T n ⊆ T n ∩ K :=
  fun _ hx => ⟨disjointed_le T n hx.2, hx.1.1⟩

theorem pairwise_disjoint_nondegeneratePiece {T : ℕ → Set RealFourSpace} : Pairwise (Function.onFun Disjoint (nondegeneratePiece K G T)) :=
  fun _ _ hmn => ((disjoint_disjointed T) hmn).mono inter_subset_right inter_subset_right

theorem iUnion_nondegeneratePiece {T : ℕ → Set RealFourSpace} (hcov : {x | x ∈ K ∧ (fderiv ℝ G x).det ≠ 0} ⊆ ⋃ n, T n) :
    ⋃ n, nondegeneratePiece K G T n = {x | x ∈ K ∧ (fderiv ℝ G x).det ≠ 0} := by
  simp only [nondegeneratePiece]
  rw [← inter_iUnion, iUnion_disjointed]
  exact inter_eq_left.2 hcov

theorem hasFDerivWithinAt_nondegeneratePiece {T : ℕ → Set RealFourSpace} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (n : ℕ) : ∀ x ∈ nondegeneratePiece K G T n, HasFDerivWithinAt G (fderiv ℝ G x) (nondegeneratePiece K G T n) x := by
  intro x hx
  have hxΩ : x ∈ Ω := hKΩ hx.1.1
  exact ((hG.differentiableOn (by simp) x hxΩ).differentiableAt
    (hΩ.mem_nhds hxΩ)).hasFDerivAt.hasFDerivWithinAt

theorem injOn_nondegeneratePiece {T : ℕ → Set RealFourSpace} (hinj : ∀ n, InjOn G (T n)) (n : ℕ) : InjOn G (nondegeneratePiece K G T n) :=
  (hinj n).mono fun _ hx => (nondegeneratePiece_subset n hx).1

end SignedPreimageCount
end MonopoleEquations
