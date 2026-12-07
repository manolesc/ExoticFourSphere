import MonopoleEquations.BundlePairOrientation.BlockRotationConjugation
open scoped ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace BlockRotationComplexStructure

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem contDiffOn_blockOperator {s : Set RealFourSpace} {fa fb fc fd : RealFourSpace → (W →L[ℝ] W')} (ha : ContDiffOn ℝ ∞ fa s)
    (hb : ContDiffOn ℝ ∞ fb s) (hc : ContDiffOn ℝ ∞ fc s) (hd : ContDiffOn ℝ ∞ fd s) :
    ContDiffOn ℝ ∞ (fun x => blockOperator (fa x) (fb x) (fc x) (fd x)) s := by
  unfold blockOperator
  refine (((contDiffOn_const.clm_comp (ha.clm_comp contDiffOn_const)).add
    (contDiffOn_const.clm_comp (hb.clm_comp contDiffOn_const))).add
    (contDiffOn_const.clm_comp (hc.clm_comp contDiffOn_const))).add
    (contDiffOn_const.clm_comp (hd.clm_comp contDiffOn_const))
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def rotationAngle (𝒜 : FiniteAtlas X) (χ : X → ℝ) : 𝒜.LocalFamily ℝ := fun a x => Real.pi / 4 * 𝒜.localize χ a x

def signedRotationFamily (𝒜 : FiniteAtlas X) (χ : X → ℝ) (sg : ℝ) (π : W →L[ℝ] W) (J : 𝒜.LocalFamily (W →L[ℝ] W)) :
    𝒜.LocalFamily (OrthogonalSum W W →L[ℝ] OrthogonalSum W W) :=
  fun a x => blockRotation (Real.cos (rotationAngle 𝒜 χ a x)) (sg * Real.sin (rotationAngle 𝒜 χ a x)) π (J a x)

theorem rotationAngle_eq_zero_of_not_mem_tsupport {χ : X → ℝ} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : (𝒜.chart a).symm x ∉ tsupport χ) :
    rotationAngle 𝒜 χ a x = 0 := by
  simp [rotationAngle, FiniteAtlas.localize, image_eq_zero_of_notMem_tsupport h]

theorem rotationAngle_eq_zero_of_not_mem_chartTargetOver {Ω : Set X} {χ : X → ℝ} (hχ : tsupport χ ⊆ Ω) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (hx' : x ∉ 𝒜.chartTargetOver Ω a) : rotationAngle 𝒜 χ a x = 0 :=
  rotationAngle_eq_zero_of_not_mem_tsupport fun h => hx' ⟨hx, hχ h⟩

theorem signedRotationFamily_eq_one_of_rotationAngle_eq_zero {χ : X → ℝ} {sg : ℝ} {π : W →L[ℝ] W} {J : 𝒜.LocalFamily (W →L[ℝ] W)} {a : Fin 𝒜.numCharts}
    {x : RealFourSpace} (h : rotationAngle 𝒜 χ a x = 0) : signedRotationFamily 𝒜 χ sg π J a x = 1 := by
  simp [signedRotationFamily, h, blockRotation_one_zero]

variable {Ω : Set X} {χ : X → ℝ} {π : W →L[ℝ] W} {J : 𝒜.LocalFamily (W →L[ℝ] W)}

theorem signedRotationFamily_mul_neg (hχ : tsupport χ ⊆ Ω) (hππ : π * π = π)
    (hJs : ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, J a x * J a x = -π ∧ J a x * π = J a x ∧ π * J a x = J a x)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    signedRotationFamily 𝒜 χ 1 π J a x * signedRotationFamily 𝒜 χ (-1) π J a x = 1 ∧ signedRotationFamily 𝒜 χ (-1) π J a x * signedRotationFamily 𝒜 χ 1 π J a x = 1 := by
  by_cases hO : x ∈ 𝒜.chartTargetOver Ω a
  · obtain ⟨h1, h2, h3⟩ := hJs a x hO
    have hcs := Real.cos_sq_add_sin_sq (rotationAngle 𝒜 χ a x)
    constructor
    · have := blockRotation_mul_blockRotation_neg hππ h1 h2 h3 (Real.cos (rotationAngle 𝒜 χ a x)) (Real.sin (rotationAngle 𝒜 χ a x))
        (by linear_combination hcs)
      simpa [signedRotationFamily] using this
    · have := blockRotation_mul_blockRotation_neg hππ h1 h2 h3 (Real.cos (rotationAngle 𝒜 χ a x)) (-Real.sin (rotationAngle 𝒜 χ a x))
        (by linear_combination hcs)
      simpa [signedRotationFamily] using this
  · have h0 := rotationAngle_eq_zero_of_not_mem_chartTargetOver hχ hx hO
    simp [signedRotationFamily_eq_one_of_rotationAngle_eq_zero h0]

theorem contDiffOn_signedRotationFamily (hA : 𝒜.IsAdmissible) (hΩ : IsOpen Ω) (hχs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ : tsupport χ ⊆ Ω) (hJ : ∀ a, ContDiffOn ℝ ∞ (J a) (𝒜.chartTargetOver Ω a)) (sg : ℝ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (signedRotationFamily 𝒜 χ sg π J a) (𝒜.chartTarget a) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  by_cases hO : x ∈ 𝒜.chartTargetOver Ω a
  · refine ⟨𝒜.chartTargetOver Ω a, hA.isOpen_chartImage Ω hΩ a, hO, ?_⟩
    have hth : ContDiffOn ℝ ∞ (rotationAngle 𝒜 χ a) (𝒜.chartTarget a ∩ 𝒜.chartTargetOver Ω a) :=
      (contDiffOn_const.mul (hA.isSmooth_localize hχs a)).mono Set.inter_subset_left
    have hJ' := (hJ a).mono (Set.inter_subset_right (s := 𝒜.chartTarget a))
    have hc := Real.contDiff_cos.comp_contDiffOn hth
    have hs : ContDiffOn ℝ ∞ (fun y => sg * Real.sin (rotationAngle 𝒜 χ a y)) (𝒜.chartTarget a ∩ 𝒜.chartTargetOver Ω a) :=
      contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn hth)
    have h1 : ContDiffOn ℝ ∞ (fun y => 1 - π + Real.cos (rotationAngle 𝒜 χ a y) • π) (𝒜.chartTarget a ∩ 𝒜.chartTargetOver Ω a) :=
      contDiffOn_const.add (hc.smul contDiffOn_const)
    have h2 : ContDiffOn ℝ ∞ (fun y => -((sg * Real.sin (rotationAngle 𝒜 χ a y)) • J a y))
        (𝒜.chartTarget a ∩ 𝒜.chartTargetOver Ω a) := (hs.smul hJ').neg
    exact contDiffOn_blockOperator h1 h2 h2 h1
  · have hnt : (𝒜.chart a).symm x ∉ tsupport χ := fun h => hO ⟨hx, hχ h⟩
    refine ⟨𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (tsupport χ)ᶜ,
      (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target
        (isClosed_tsupport χ).isOpen_compl, ⟨hx, hnt⟩, ?_⟩
    exact contDiffOn_const.congr fun y hy => signedRotationFamily_eq_one_of_rotationAngle_eq_zero (rotationAngle_eq_zero_of_not_mem_tsupport hy.2.2)

theorem signedRotationFamily_comp_transition_comm (hA : 𝒜.IsAdmissible) (hχ : tsupport χ ⊆ Ω) (sg : ℝ) (κ : TransitionCocycle 𝒜 W) (hπκ : κ.IsConstantBundleMap κ π)
    (hJκ : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, J a x * κ a b x = κ a b x * J b (𝒜.transition a b x))
    (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    signedRotationFamily 𝒜 χ sg π J a x ∘L blockOperator (κ a b x) 0 0 (κ a b x) =
      blockOperator (κ a b x) 0 0 (κ a b x) ∘L signedRotationFamily 𝒜 χ sg π J b (𝒜.transition a b x) := by
  have hf : rotationAngle 𝒜 χ a x = rotationAngle 𝒜 χ b (𝒜.transition a b x) := by
    simp only [rotationAngle]; rw [hA.isCompatible_localize χ a b x hx]
  by_cases hO : x ∈ 𝒜.chartTargetOver Ω a
  · simp only [signedRotationFamily, ← hf]
    exact blockRotation_comp_diagonal_comm _ _ _ _ _ _ _ (hπκ a b x hx).symm (hJκ a b x ⟨hx, hO⟩)
  · have h0 := rotationAngle_eq_zero_of_not_mem_chartTargetOver hχ (hA.overlap_subset a b hx) hO
    rw [signedRotationFamily_eq_one_of_rotationAngle_eq_zero h0, signedRotationFamily_eq_one_of_rotationAngle_eq_zero (hf.symm.trans h0)]
    ext1 z; rfl

theorem signedRotationFamily_comp_diagonal_comm (hχ : tsupport χ ⊆ Ω) (sg : ℝ) {π' : W' →L[ℝ] W'} {J' : 𝒜.LocalFamily (W' →L[ℝ] W')}
    (g : W →L[ℝ] W') (hπ : π' ∘L g = g ∘L π)
    (hJ : ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, J' a x ∘L g = g ∘L J a x) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    signedRotationFamily 𝒜 χ sg π' J' a x ∘L blockOperator g 0 0 g = blockOperator g 0 0 g ∘L signedRotationFamily 𝒜 χ sg π J a x := by
  by_cases hO : x ∈ 𝒜.chartTargetOver Ω a
  · exact blockRotation_comp_diagonal_comm _ _ _ _ _ _ _ hπ (hJ a x hO)
  · have h0 := rotationAngle_eq_zero_of_not_mem_chartTargetOver hχ hx hO
    rw [signedRotationFamily_eq_one_of_rotationAngle_eq_zero h0, signedRotationFamily_eq_one_of_rotationAngle_eq_zero h0]
    ext1 z; rfl

end
end BlockRotationComplexStructure
end MonopoleEquations
