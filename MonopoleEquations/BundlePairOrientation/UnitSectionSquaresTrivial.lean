import MonopoleEquations.BundlePairOrientation.QuaternionUnitSectionSquareRoot
open scoped Quaternion ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace QuaternionUnitSectionSquareRoot

theorem unitSectionSquaresTrivialOffZeros_of_perturbation [Fact ImaginaryPerturbationAvoidsNonpos] [Fact AtlasPropertiesHold] : UnitSectionSquaresTrivialOffZeros := by
  intro X _ _ _ _ _ _ _ 𝒜 κ κ' g hκ hκ' hg
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  obtain ⟨w, η, hw, hη, hgen⟩ := (Fact.out : ImaginaryPerturbationAvoidsNonpos) X 𝒜 κ κ' g hκ hκ' hg
  have hu : κ.IsSmoothSection fun a x => 1 + η a x := ⟨isSmooth_add (isSmooth_const 1) hη.1.1, isSection_add (isSection_one hκ) hη.1.2⟩
  have hunp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, IsNotNonpositiveReal (1 + η a x) := fun a x hx => isNotNonpositiveReal_one_add_of_re_eq_zero (hη.2 a x hx)
  have hu0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 1 + η a x ≠ 0 := fun a x hx => ne_zero_of_isNotNonpositiveReal (hunp a x hx)
  obtain ⟨h, hh, hsq⟩ : ∃ h : 𝒜.LocalFamily ℍ, κ.IsUnitSection h ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, h a x * h a x = normalize (1 + η a x) := ⟨_, isUnitSection_normalize_add_norm_and_mul_self hκ hu hunp⟩
  obtain ⟨g1, hg1, hg1n, hg1e, hg1np⟩ : ∃ g1 : 𝒜.LocalFamily ℍ, κ.IsSmoothSection g1 ∧ (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖g1 a x‖ = 1) ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, g1 a x = g a x * (h a x * h a x)) ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, w a x = 0 → IsNotNonpositiveReal (g1 a x)) := by
    refine ⟨fun a x => g a x * normalize (1 + η a x),
      ⟨isSmooth_mul hg.1.1 (isSmooth_normalize hu.1 hu0), isSection_mul hκ hg.1.2 (isSection_normalize hκ hu.2)⟩, ?_, ?_, ?_⟩
    · intro a x hx
      simp only [norm_mul, hg.2 a x hx, norm_normalize (hu0 a x hx), mul_one]
    · intro a x hx
      simp only [hsq a x hx]
    · intro a x hx hw0
      exact isNotNonpositiveReal_mul_normalize (hu0 a x hx) (hgen a x hx hw0)
  set nw : 𝒜.LocalFamily ℝ := fun a x => ‖w a x‖ with hnw
  have hnwF : 𝒜.IsCompatible nw := isCompatible_norm_of_isSection hκ' hw.1.2
  have hnwC : Continuous (𝒜.globalize nw) :=
    hA.continuous_globalize ⟨hnwF, fun a => (hw.1.1 a).continuousOn.norm⟩
  set ng : 𝒜.LocalFamily ℝ := fun a x => ‖g1 a x + 1‖ with hng
  have hngF : 𝒜.IsCompatible ng := isCompatible_norm_of_isSection hκ (isSection_add hg1.2 (isSection_one hκ))
  have hngC : Continuous (𝒜.globalize ng) :=
    hA.continuous_globalize ⟨hngF, fun a => ((hg1.1 a).continuousOn.add continuousOn_const).norm⟩
  set Z : Set X := {p | 𝒜.globalize nw p = 0} with hZ
  set Y : Set X := {p | 𝒜.globalize ng p = 0} with hY
  have hZc : IsClosed Z := isClosed_eq hnwC continuous_const
  have hYc : IsClosed Y := isClosed_eq hngC continuous_const
  have hZY : Z ⊆ Yᶜ := by
    intro p hpZ hpY
    have hx : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart (𝒜.chartIndex p)).map_source (hA.mem_chart_chartIndex_source p)
    have hw0 : w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) = 0 := norm_eq_zero.mp hpZ
    have hg0 : g1 (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) + 1 = 0 := norm_eq_zero.mp hpY
    apply hg1np _ _ hx hw0 (-1) (by norm_num)
    rw [eq_neg_of_add_eq_zero_left hg0]; simp
  obtain ⟨O, hO, hZO, hOY⟩ := normal_exists_closure_subset hZc hYc.isOpen_compl hZY
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 4) (n := ⊤) hYc
    isClosed_closure (Set.disjoint_left.mpr fun p hpY hpO => hOY hpO hpY)
  set χ : 𝒜.LocalFamily ℝ := 𝒜.localize f with hχ
  have hχF : 𝒜.IsCompatible χ := hA.isCompatible_localize _
  have hχS : 𝒜.IsSmooth χ := hA.isSmooth_localize f.contMDiff
  have hχ01 : ∀ a x, 0 ≤ χ a x ∧ χ a x ≤ 1 := fun a x => hf01 _
  have h1χF : 𝒜.IsCompatible fun a x => 1 - χ a x := by
    intro a b x hx; dsimp only; rw [hχF a b x hx]
  obtain ⟨m2, hm2, hm2n, hm2np, hm2e⟩ : ∃ m2 : 𝒜.LocalFamily ℍ, κ.IsSmoothSection m2 ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖m2 a x‖ = 1) ∧ (∀ a, ∀ x ∈ 𝒜.chartTarget a, IsNotNonpositiveReal (m2 a x)) ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, (𝒜.chart a).symm x ∈ O → m2 a x = star (g1 a x)) := by
    have hznp : ∀ a, ∀ x ∈ 𝒜.chartTarget a, IsNotNonpositiveReal ((1 - χ a x) • (1 : ℍ) + χ a x • star (g1 a x)) := by
      intro a x hx
      refine isNotNonpositiveReal_segment_one_of_ne_neg_one (hχ01 a x).1 (hχ01 a x).2 (by rw [norm_star]; exact hg1n a x hx) ?_
      intro hχ0 hst
      apply hχ0
      have hg : g1 a x + 1 = 0 := by
        rw [← star_star (g1 a x), hst]; simp
      have hyY : (𝒜.chart a).symm x ∈ Y := by
        show 𝒜.globalize ng ((𝒜.chart a).symm x) = 0
        rw [hA.globalize_chart_symm hngF a x hx]
        simp only [hng, hg, norm_zero]
      exact hf0 hyY
    have hz : κ.IsSmoothSection fun a x => (1 - χ a x) • (1 : ℍ) + χ a x • star (g1 a x) :=
      ⟨isSmooth_add (isSmooth_smul (fun a => contDiffOn_const.sub (hχS a)) (isSmooth_const 1))
          (isSmooth_smul hχS (isSmooth_star hg1.1)),
        isSection_add (isSection_smul h1χF (isSection_one hκ)) (isSection_smul hχF (isSection_star hκ hg1.2))⟩
    refine ⟨fun a x => normalize ((1 - χ a x) • (1 : ℍ) + χ a x • star (g1 a x)),
      ⟨isSmooth_normalize hz.1 fun a x hx => ne_zero_of_isNotNonpositiveReal (hznp a x hx), isSection_normalize hκ hz.2⟩,
      fun a x hx => norm_normalize (ne_zero_of_isNotNonpositiveReal (hznp a x hx)),
      fun a x hx => isNotNonpositiveReal_normalize (hznp a x hx), ?_⟩
    intro a x hx hxO
    have h1 : χ a x = 1 := hf1 (subset_closure hxO)
    simp only [h1, sub_self, zero_smul, one_smul, zero_add]
    exact normalize_eq_self_of_norm_eq_one (by rw [norm_star]; exact hg1n a x hx)
  obtain ⟨m, hm, hmsq⟩ : ∃ m : 𝒜.LocalFamily ℍ, κ.IsUnitSection m ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, m a x * m a x = normalize (m2 a x) := ⟨_, isUnitSection_normalize_add_norm_and_mul_self hκ hm2 hm2np⟩
  have hΩ : {p | w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0} = Zᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, hZ, FiniteAtlas.globalize, hnw, norm_eq_zero]
  refine ⟨w, h, m, Oᶜ, hw, hh, hm, hO.isClosed_compl, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact isSmooth_mul (isSmooth_mul hg.1.1 (isSmooth_mul hh.1.1 hh.1.1)) (isSmooth_mul hm.1.1 hm.1.1)
  · exact isSection_mul hκ (isSection_mul hκ hg.1.2 (isSection_mul hκ hh.1.2 hh.1.2)) (isSection_mul hκ hm.1.2 hm.1.2)
  · intro a x hx
    simp only [norm_mul, hg.2 a x hx, hh.2 a x hx, hm.2 a x hx, mul_one]
  · rw [hΩ]; exact hZc.isOpen_compl
  · rw [hΩ]; exact Set.compl_subset_compl.mpr hZO
  · intro a
    rw [hΩ]
    ext x
    simp only [FiniteAtlas.chartTargetOver, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hne⟩
      refine ⟨hx, fun h0 => hne ?_⟩
      show 𝒜.globalize nw ((𝒜.chart a).symm x) = 0
      rw [hA.globalize_chart_symm hnwF a x hx]
      simp only [hnw, h0, norm_zero]
    · rintro ⟨hx, hne⟩
      refine ⟨hx, fun h0 => hne ?_⟩
      have h0' : 𝒜.globalize nw ((𝒜.chart a).symm x) = 0 := h0
      rw [hA.globalize_chart_symm hnwF a x hx] at h0'
      exact norm_eq_zero.mp h0'
  · intro a x hx hxK
    have hxO : (𝒜.chart a).symm x ∈ O := by simpa using hxK
    rw [hmsq a x hx, normalize_eq_self_of_norm_eq_one (hm2n a x hx), hm2e a x hx hxO, ← hg1e a x hx]
    exact mul_star_eq_one_of_norm_eq_one (hg1n a x hx)

end QuaternionUnitSectionSquareRoot

theorem unitSectionSquaresTrivialOffZeros [Fact ImaginaryPerturbationAvoidsNonpos] [Fact AtlasPropertiesHold] : UnitSectionSquaresTrivialOffZeros := QuaternionUnitSectionSquareRoot.unitSectionSquaresTrivialOffZeros_of_perturbation

instance instFactUnitSectionSquaresTrivialOffZeros [Fact ImaginaryPerturbationAvoidsNonpos] [Fact AtlasPropertiesHold] : Fact UnitSectionSquaresTrivialOffZeros :=
  ⟨unitSectionSquaresTrivialOffZeros⟩

end MonopoleEquations
