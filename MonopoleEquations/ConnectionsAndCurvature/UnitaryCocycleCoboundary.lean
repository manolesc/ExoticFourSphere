import MonopoleEquations.ConnectionsAndCurvature.SmoothTransitionProjectorSection
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations

theorem unitaryCocycleIsCoboundary_of_linearODEWellPosed [Fact LinearODEWellPosed] : UnitaryCocycleIsCoboundary := by
  intro R _ _ _ _ _ ι _ Ω z V k hΩ hst hV hVΩ hcov hk hu hc
  classical
  open CocycleTrivialization in
  rcases Ω.eq_empty_or_nonempty with hE | hne
  · refine ⟨fun _ _ => 1, fun a => contDiffOn_const, ?_, ?_⟩
    · intro a y hy; exact absurd (hVΩ a hy) (by simp [hE])
    · intro a b y hy; exact absurd (hVΩ a hy.1) (by simp [hE])
  obtain ⟨χ, hχ⟩ := CocycleTrivialization.exists_isSquarePartitionOfUnity hV hcov
  have hz : z ∈ Ω := hst.mem hne
  obtain ⟨a₀, ha₀⟩ := hcov z hz
  have hmm : ∀ a b, ContDiffOn ℝ ∞ (CocycleTrivialization.projectorMatrix χ V k a b) Ω := by
    intro a b
    refine CocycleTrivialization.contDiffOn_smul_indicator (φ := fun y => χ a y * χ b y) hΩ ((hV a).inter (hV b))
      ((hχ.contDiffOn a).mul (hχ.contDiffOn b)) (hk a b) ?_
    intro y hy hab
    by_cases ha : y ∈ V a
    · have hb : y ∉ V b := fun hb => hab ⟨ha, hb⟩
      filter_upwards [hχ.eventually_eq_zero_of_not_mem b y hy hb] with x hx
      simp [hx]
    · filter_upwards [hχ.eventually_eq_zero_of_not_mem a y hy ha] with x hx
      simp [hx]
  have hnn : ∀ a b, ContDiffOn ℝ ∞ (CocycleTrivialization.trivializationMatrix χ V k a b) (V a) := by
    intro a b
    refine CocycleTrivialization.contDiffOn_smul_indicator (φ := fun y => χ b y) (hV a) ((hV a).inter (hV b))
      ((hχ.contDiffOn b).mono (hVΩ a)) (hk a b) ?_
    intro y hy hab
    exact hχ.eventually_eq_zero_of_not_mem b y (hVΩ a hy) (fun hb => hab ⟨hy, hb⟩)
  set P : RealFourSpace → (ι → R) →L[ℝ] (ι → R) := fun y => CocycleTrivialization.matrixLeftMulCLM (fun a b => CocycleTrivialization.projectorMatrix χ V k a b y)
    with hPdef
  have hP : ContDiffOn ℝ ∞ P Ω := CocycleTrivialization.contDiffOn_matrixLeftMulCLM hmm
  have hPP : ∀ y ∈ Ω, ∀ v, P y (P y v) = P y v := by
    intro y hy v
    obtain ⟨c, hyc⟩ := hcov y hy
    simp only [hPdef, CocycleTrivialization.matrixLeftMulCLM_apply]
    exact CocycleTrivialization.mulVec_mulVec_eq_of_starDotProduct_self_eq_one (CocycleTrivialization.projectorMatrix_eq_weightedFrame_mul_star hu hc hχ hy hyc) (CocycleTrivialization.starDotProduct_weightedFrame_self hu hc hχ hy hyc) v
  have hPa : ∀ y ∈ Ω, ∀ s t, CocycleTrivialization.starDotProduct (P y s) t = CocycleTrivialization.starDotProduct s (P y t) := by
    intro y hy s t
    obtain ⟨c, hyc⟩ := hcov y hy
    simp only [hPdef, CocycleTrivialization.matrixLeftMulCLM_apply]
    exact CocycleTrivialization.starDotProduct_mulVec_eq_starDotProduct_mulVec (CocycleTrivialization.projectorMatrix_eq_weightedFrame_mul_star hu hc hχ hy hyc) s t
  set e0 := CocycleTrivialization.weightedFrame χ V k a₀ z with he0def
  have he0n : CocycleTrivialization.starDotProduct e0 e0 = 1 := CocycleTrivialization.starDotProduct_weightedFrame_self hu hc hχ hz ha₀
  have he0 : P z e0 = e0 := by
    simp only [hPdef, CocycleTrivialization.matrixLeftMulCLM_apply]
    rw [CocycleTrivialization.mulVec_eq_mul_starDotProduct (CocycleTrivialization.projectorMatrix_eq_weightedFrame_mul_star hu hc hχ hz ha₀), he0n]
    funext a; simp [he0def]
  obtain ⟨S, hS, hSP⟩ := CocycleTrivialization.exists_contDiffOn_section_of_projector hΩ hst hP hPP hPa e0 he0
  refine ⟨fun a y => ∑ b, CocycleTrivialization.trivializationMatrix χ V k a b y * S y b, ?_, ?_, ?_⟩
  · intro a
    exact ContDiffOn.sum fun b _ => (hnn a b).mul ((contDiffOn_pi.1 hS b).mono (hVΩ a))
  · intro a y hya
    have hy := hVΩ a hya
    set e := CocycleTrivialization.weightedFrame χ V k a y
    have hh : ∑ b, CocycleTrivialization.trivializationMatrix χ V k a b y * S y b = CocycleTrivialization.starDotProduct e (S y) := by
      simp only [CocycleTrivialization.starDotProduct, CocycleTrivialization.trivializationMatrix_eq_star_weightedFrame hu hc hχ hy hya, e]
    show (∑ b, CocycleTrivialization.trivializationMatrix χ V k a b y * S y b) ∈ unitary R
    rw [hh]
    refine CocycleTrivialization.mem_unitary_of_star_mul_self_eq_one ?_
    obtain ⟨h1, h2⟩ := hSP y hy
    have hPm := CocycleTrivialization.mulVec_eq_mul_starDotProduct (CocycleTrivialization.projectorMatrix_eq_weightedFrame_mul_star hu hc hχ hy hya) (S y)
    have h3 : P y (S y) = fun b => e b * CocycleTrivialization.starDotProduct e (S y) := by
      simp only [hPdef, CocycleTrivialization.matrixLeftMulCLM_apply]; exact hPm
    rw [CocycleTrivialization.star_starDotProduct, ← CocycleTrivialization.starDotProduct_mul_right, ← h3, h1, h2, he0n]
  · intro a b y hy
    show k a b y * (∑ c, CocycleTrivialization.trivializationMatrix χ V k b c y * S y c) = ∑ c, CocycleTrivialization.trivializationMatrix χ V k a c y * S y c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, CocycleTrivialization.cocycle_mul_trivializationMatrix hu hc hχ (hVΩ a hy.1) hy.1 hy.2]

instance instFactUnitaryCocycleIsCoboundary [Fact LinearODEWellPosed] : Fact UnitaryCocycleIsCoboundary := ⟨unitaryCocycleIsCoboundary_of_linearODEWellPosed⟩

end MonopoleEquations
