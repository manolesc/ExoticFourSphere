import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric
noncomputable section
namespace MonopoleEquations
namespace FourSphereCharts

abbrev RealFiveSpace := EuclideanSpace ℝ (Fin (4 + 1))
abbrev FourSphere := Metric.sphere (0 : RealFiveSpace) 1

theorem fact_finrank_realFiveSpace : Fact (Module.finrank ℝ RealFiveSpace = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
attribute [local instance] fact_finrank_realFiveSpace

def orthComplIsometry (v : FourSphere) : (ℝ ∙ (v : RealFiveSpace))ᗮ ≃ₗᵢ[ℝ] RealFourSpace :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 4 (ne_zero_of_mem_unit_sphere v)).repr

theorem orthogonal_span_singleton_neg (v : FourSphere) : (ℝ ∙ (v : RealFiveSpace))ᗮ = (ℝ ∙ ((-v : FourSphere) : RealFiveSpace))ᗮ := by
  ext w; simp [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_neg_left]

def antipodalComplEquiv (v : FourSphere) : RealFourSpace ≃L[ℝ] RealFourSpace :=
  (orthComplIsometry v).symm.toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.ofEq _ _ (orthogonal_span_singleton_neg v)).trans (orthComplIsometry (-v)).toContinuousLinearEquiv)

theorem antipodalComplEquiv_apply_eq (v : FourSphere) (y : RealFourSpace) (w : (ℝ ∙ ((-v : FourSphere) : RealFiveSpace))ᗮ) (hw : (w : RealFiveSpace) = (orthComplIsometry v).symm y) :
    antipodalComplEquiv v y = orthComplIsometry (-v) w := by
  show orthComplIsometry (-v) _ = _
  congr 1; exact Subtype.ext hw.symm

theorem stereographic_apply_eq_orthComplIsometry (v : FourSphere) (x : FourSphere) :
    stereographic' 4 v x = orthComplIsometry v (stereographic (norm_eq_of_mem_sphere v) x) := rfl

theorem coe_stereographic_symm_apply (v : FourSphere) (y : RealFourSpace) :
    ((stereographic' 4 v).symm y : RealFiveSpace) = (‖((orthComplIsometry v).symm y : RealFiveSpace)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • ((orthComplIsometry v).symm y : RealFiveSpace) +
        (‖((orthComplIsometry v).symm y : RealFiveSpace)‖ ^ 2 + 4)⁻¹ • (‖((orthComplIsometry v).symm y : RealFiveSpace)‖ ^ 2 - 4) • (v : RealFiveSpace) :=
  stereographic'_symm_apply v y

theorem orthogonalProjection_orthogonal_span_neg_self (v : FourSphere) :
    (ℝ ∙ ((-v : FourSphere) : RealFiveSpace))ᗮ.orthogonalProjectionOnto (v : RealFiveSpace) = 0 := by
  have h := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero (𝕜 := ℝ) ((-v : FourSphere) : RealFiveSpace)
  have : (v : RealFiveSpace) = -((-v : FourSphere) : RealFiveSpace) := by simp
  rw [this, map_neg, h, neg_zero]

theorem stereographic_neg_stereographic_symm (v : FourSphere) (y : RealFourSpace) (hy : y ≠ 0) :
    stereographic' 4 (-v) ((stereographic' 4 v).symm y) = (4 / ‖y‖ ^ 2) • antipodalComplEquiv v y := by
  set w := (orthComplIsometry v).symm y with hwdef
  have hw0 : ⟪(v : RealFiveSpace), (w : RealFiveSpace)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have hnw : ‖(w : RealFiveSpace)‖ = ‖y‖ := by
    rw [show ‖(w : RealFiveSpace)‖ = ‖w‖ from rfl, hwdef, LinearIsometryEquiv.norm_map]
  have hvv : ⟪(v : RealFiveSpace), (v : RealFiveSpace)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v]; norm_num
  set w' : (ℝ ∙ ((-v : FourSphere) : RealFiveSpace))ᗮ := ⟨(w : RealFiveSpace), (orthogonal_span_singleton_neg v) ▸ w.2⟩ with hw'def
  rw [antipodalComplEquiv_apply_eq v y w' rfl, stereographic_apply_eq_orthComplIsometry, ← map_smul]
  congr 1
  apply Subtype.ext
  have hx := coe_stereographic_symm_apply v y
  rw [← hwdef, hnw] at hx
  rw [stereographic_apply, hx]
  have hp : (ℝ ∙ ((-v : FourSphere) : RealFiveSpace))ᗮ.orthogonalProjectionOnto (w : RealFiveSpace) = w' :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w'
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hproj : (ℝ ∙ ((-v : FourSphere) : RealFiveSpace))ᗮ.orthogonalProjectionOnto
      ((‖y‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w : RealFiveSpace) + (‖y‖ ^ 2 + 4)⁻¹ • (‖y‖ ^ 2 - 4) • (v : RealFiveSpace)) =
      ((‖y‖ ^ 2 + 4)⁻¹ * 4) • w' := by
    rw [map_add, map_smul, map_smul, map_smul, map_smul, hp, orthogonalProjection_orthogonal_span_neg_self, smul_zero, smul_zero, add_zero,
      smul_smul]
  have hin : ⟪((-v : FourSphere) : RealFiveSpace), (‖y‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w : RealFiveSpace) +
      (‖y‖ ^ 2 + 4)⁻¹ • (‖y‖ ^ 2 - 4) • (v : RealFiveSpace)⟫ = -((‖y‖ ^ 2 + 4)⁻¹ * (‖y‖ ^ 2 - 4)) := by
    simp only [coe_neg_sphere, inner_add_right, inner_smul_right, inner_neg_left, hw0, hvv]
    ring_nf
  rw [hproj, hin, smul_smul]
  congr 1
  field_simp
  ring_nf

theorem toQuaternion_ofQuaternion (p : ℍ) : toQuaternion (ofQuaternion p) = p := by ext <;> simp [toQuaternion, ofQuaternion, quaternionCoords]
theorem ofQuaternion_toQuaternion (y : RealFourSpace) : ofQuaternion (toQuaternion y) = y := by ext i; fin_cases i <;> simp [toQuaternion, ofQuaternion, quaternionCoords]
theorem ofQuaternion_smul (c : ℝ) (p : ℍ) : ofQuaternion (c • p) = c • ofQuaternion p := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]

def quaternionConjCLM : RealFourSpace →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := fun y => ofQuaternion (star (toQuaternion y))
    map_add' := fun y z => by ext i; fin_cases i <;> simp [ofQuaternion, toQuaternion, quaternionCoords] <;> ring_nf
    map_smul' := fun c y => by ext i; fin_cases i <;> simp [ofQuaternion, toQuaternion, quaternionCoords] }
theorem quaternionConjCLM_apply (y : RealFourSpace) : quaternionConjCLM y = ofQuaternion (star (toQuaternion y)) := rfl
theorem quaternionConjCLM_quaternionConjCLM (y : RealFourSpace) : quaternionConjCLM (quaternionConjCLM y) = y := by
  rw [quaternionConjCLM_apply, quaternionConjCLM_apply, toQuaternion_ofQuaternion, star_star, ofQuaternion_toQuaternion]

theorem normSq_toQuaternion (y : RealFourSpace) : Quaternion.normSq (toQuaternion y) = ‖y‖ ^ 2 := by
  rw [Quaternion.normSq_def', EuclideanSpace.real_norm_sq_eq]
  simp [toQuaternion, Fin.sum_univ_four]

theorem quaternionNegInv_eq (y : RealFourSpace) : quaternionNegInv y = -(‖y‖ ^ 2)⁻¹ • quaternionConjCLM y := by
  rw [quaternionNegInv, Quaternion.inv_def, normSq_toQuaternion, ← neg_smul, ofQuaternion_smul]; rfl

theorem quaternionNegInv_quaternionNegInv (y : RealFourSpace) : quaternionNegInv (quaternionNegInv y) = y := by
  simp only [quaternionNegInv, toQuaternion_ofQuaternion, inv_neg, neg_neg, inv_inv, ofQuaternion_toQuaternion]

def halfEquiv : RealFourSpace ≃L[ℝ] RealFourSpace := ContinuousLinearEquiv.equivOfInverse
  ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ RealFourSpace) ((2 : ℝ) • ContinuousLinearMap.id ℝ RealFourSpace)
  (fun y => by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]; norm_num)
  (fun y => by simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]; norm_num)
theorem halfEquiv_symm_apply (y : RealFourSpace) : halfEquiv.symm y = (2 : ℝ) • y := rfl

def negHalfConjEquiv (v : FourSphere) : RealFourSpace ≃L[ℝ] RealFourSpace := ContinuousLinearEquiv.equivOfInverse
  ((-(1 / 2) : ℝ) • (quaternionConjCLM ∘L ((antipodalComplEquiv v).symm : RealFourSpace →L[ℝ] RealFourSpace)))
  ((-2 : ℝ) • (((antipodalComplEquiv v : RealFourSpace ≃L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace) ∘L quaternionConjCLM))
  (fun z => by
    simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul,
      ContinuousLinearEquiv.coe_coe, quaternionConjCLM_quaternionConjCLM, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
    norm_num)
  (fun y => by
    simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul,
      ContinuousLinearEquiv.coe_coe, quaternionConjCLM_quaternionConjCLM, ContinuousLinearEquiv.symm_apply_apply, smul_smul]
    norm_num)
theorem negHalfConjEquiv_apply (v : FourSphere) (z : RealFourSpace) : negHalfConjEquiv v z = (-(1 / 2) : ℝ) • quaternionConjCLM ((antipodalComplEquiv v).symm z) := rfl

theorem trans_continuousLinearEquiv_mem_maximalAtlas {M : Type} [TopologicalSpace M] [ChartedSpace RealFourSpace M] [IsManifold (𝓡 4) ∞ M]
    {e : OpenPartialHomeomorph M RealFourSpace} (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (D : RealFourSpace ≃L[ℝ] RealFourSpace) :
    e ≫ₕ D.toHomeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · have h1 := contMDiffOn_of_mem_maximalAtlas he
    have h2 : ContMDiff (𝓡 4) (𝓡 4) ∞ D := D.contDiff.contMDiff
    exact (h2.comp_contMDiffOn h1).mono (fun x hx => hx.1)
  · have h1 := contMDiffOn_symm_of_mem_maximalAtlas he
    have h2 : ContMDiff (𝓡 4) (𝓡 4) ∞ D.symm := D.symm.contDiff.contMDiff
    exact h1.comp h2.contMDiffOn (fun y hy => hy.2)

theorem diffeomorph_trans_mem_maximalAtlas {X M : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    [TopologicalSpace M] [ChartedSpace RealFourSpace M] [IsManifold (𝓡 4) ∞ M] (f : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ M)
    {e : OpenPartialHomeomorph M RealFourSpace} (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) :
    f.toHomeomorph.toOpenPartialHomeomorph ≫ₕ e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · exact (contMDiffOn_of_mem_maximalAtlas he).comp f.contMDiff.contMDiffOn (fun x hx => hx.2)
  · exact f.symm.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono (fun y hy => hy.1))

theorem stereographic_apply_neg_self (w : FourSphere) : stereographic' 4 w (-w) = 0 := by
  rw [stereographic_apply_eq_orthComplIsometry, stereographic_apply_neg, map_zero]

theorem stereographic_symm_eq_neg_iff (w : FourSphere) (z : RealFourSpace) : (stereographic' 4 w).symm z = -w ↔ z = 0 := by
  have hs : -w ∈ (stereographic' 4 w).source := by
    rw [stereographic'_source]; exact fun h => ne_neg_of_mem_unit_sphere ℝ w (Set.mem_singleton_iff.1 h).symm
  constructor
  · intro h
    have := (stereographic' 4 w).right_inv (x := z) (by simp)
    rw [h, stereographic_apply_neg_self] at this; exact this.symm
  · rintro rfl
    rw [← stereographic_apply_neg_self w]; exact (stereographic' 4 w).left_inv hs

def halvedStereographic (v : FourSphere) : OpenPartialHomeomorph FourSphere RealFourSpace :=
  stereographic' 4 v ≫ₕ halfEquiv.toHomeomorph.toOpenPartialHomeomorph
def antipodalStereographic (v : FourSphere) : OpenPartialHomeomorph FourSphere RealFourSpace :=
  stereographic' 4 (-v) ≫ₕ (negHalfConjEquiv v).toHomeomorph.toOpenPartialHomeomorph

theorem halvedStereographic_source (v : FourSphere) : (halvedStereographic v).source = {v}ᶜ := by simp [halvedStereographic]
theorem antipodalStereographic_source (v : FourSphere) : (antipodalStereographic v).source = {-v}ᶜ := by simp [antipodalStereographic]
theorem halvedStereographic_target (v : FourSphere) : (halvedStereographic v).target = Set.univ := by simp [halvedStereographic]
theorem antipodalStereographic_target (v : FourSphere) : (antipodalStereographic v).target = Set.univ := by simp [antipodalStereographic]
theorem halvedStereographic_symm (v : FourSphere) (y : RealFourSpace) : (halvedStereographic v).symm y = (stereographic' 4 v).symm ((2 : ℝ) • y) := rfl
theorem antipodalStereographic_symm (v : FourSphere) (y : RealFourSpace) : (antipodalStereographic v).symm y = (stereographic' 4 (-v)).symm ((negHalfConjEquiv v).symm y) := rfl
theorem halvedStereographic_apply (v : FourSphere) (x : FourSphere) : halvedStereographic v x = halfEquiv (stereographic' 4 v x) := rfl
theorem antipodalStereographic_apply (v : FourSphere) (x : FourSphere) : antipodalStereographic v x = negHalfConjEquiv v (stereographic' 4 (-v) x) := rfl

theorem halvedStereographic_symm_mem_source_iff (v : FourSphere) (y : RealFourSpace) : (halvedStereographic v).symm y ∈ (antipodalStereographic v).source ↔ y ≠ 0 := by
  rw [halvedStereographic_symm, antipodalStereographic_source, Set.mem_compl_iff, Set.mem_singleton_iff, stereographic_symm_eq_neg_iff, smul_eq_zero]
  simp

theorem antipodalStereographic_symm_mem_source_iff (v : FourSphere) (y : RealFourSpace) : (antipodalStereographic v).symm y ∈ (halvedStereographic v).source ↔ y ≠ 0 := by
  have key := stereographic_symm_eq_neg_iff (-v) ((negHalfConjEquiv v).symm y)
  rw [neg_neg] at key
  rw [antipodalStereographic_symm, halvedStereographic_source, Set.mem_compl_iff, Set.mem_singleton_iff, key]
  simp

theorem antipodalStereographic_halvedStereographic_symm (v : FourSphere) (y : RealFourSpace) (hy : y ≠ 0) : antipodalStereographic v ((halvedStereographic v).symm y) = quaternionNegInv y := by
  have h2 : (2 : ℝ) • y ≠ 0 := smul_ne_zero two_ne_zero hy
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [halvedStereographic_symm, antipodalStereographic_apply, stereographic_neg_stereographic_symm v _ h2, negHalfConjEquiv_apply]
  simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply]
  rw [smul_smul, smul_smul, quaternionNegInv_eq, norm_smul]
  congr 1
  simp only [Real.norm_eq_abs, abs_two]
  field_simp
  ring_nf

theorem halvedStereographic_antipodalStereographic_symm (v : FourSphere) (y : RealFourSpace) (hy : y ≠ 0) : halvedStereographic v ((antipodalStereographic v).symm y) = quaternionNegInv y := by
  have hx : (antipodalStereographic v).symm y ∈ (halvedStereographic v).source := (antipodalStereographic_symm_mem_source_iff v y).2 hy
  set z := halvedStereographic v ((antipodalStereographic v).symm y)
  have hz0 : (halvedStereographic v).symm z = (antipodalStereographic v).symm y := (halvedStereographic v).left_inv hx
  have hxs : (antipodalStereographic v).symm y ∈ (antipodalStereographic v).source := (antipodalStereographic v).map_target (by rw [antipodalStereographic_target]; trivial)
  have hz : z ≠ 0 := (halvedStereographic_symm_mem_source_iff v z).1 (by rw [hz0]; exact hxs)
  have h := antipodalStereographic_halvedStereographic_symm v z hz
  rw [hz0, (antipodalStereographic v).right_inv (by rw [antipodalStereographic_target]; trivial)] at h
  rw [h, quaternionNegInv_quaternionNegInv]

def northPole : FourSphere := ⟨EuclideanSpace.single 0 1, by simp⟩

def sphereInversionCharts (v : FourSphere) : InversionChartPair FourSphere where
  chart := ![halvedStereographic v, antipodalStereographic v]
  chart_mem_maximalAtlas a := by
    fin_cases a
    · exact trans_continuousLinearEquiv_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 4) (n := ∞) (show stereographic' 4 v ∈ atlas RealFourSpace FourSphere from ⟨v, rfl⟩)) _
    · exact trans_continuousLinearEquiv_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 4) (n := ∞) (show stereographic' 4 (-v) ∈ atlas RealFourSpace FourSphere from ⟨-v, rfl⟩)) _
  exists_mem_chart_source p := by
    by_cases h : p = v
    · refine ⟨1, ?_⟩
      show p ∈ (antipodalStereographic v).source
      rw [antipodalStereographic_source, h]; exact fun h' => ne_neg_of_mem_unit_sphere ℝ v (Set.mem_singleton_iff.1 h')
    · refine ⟨0, ?_⟩
      show p ∈ (halvedStereographic v).source
      rw [halvedStereographic_source]; exact h
  chart_target_eq_univ a := by fin_cases a <;> simp [halvedStereographic_target, antipodalStereographic_target]
  symm_mem_source_iff_ne_zero a b hab y := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact halvedStereographic_symm_mem_source_iff v y
    · exact antipodalStereographic_symm_mem_source_iff v y
    · exact absurd rfl hab
  transition_eq_quaternionNegInv a b hab y hy := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact antipodalStereographic_halvedStereographic_symm v y hy
    · exact halvedStereographic_antipodalStereographic_symm v y hy
    · exact absurd rfl hab

def comapDiffeomorph {X M : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    [TopologicalSpace M] [ChartedSpace RealFourSpace M] [IsManifold (𝓡 4) ∞ M] (f : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ M)
    (T : InversionChartPair M) : InversionChartPair X where
  chart a := f.toHomeomorph.toOpenPartialHomeomorph ≫ₕ T.chart a
  chart_mem_maximalAtlas a := diffeomorph_trans_mem_maximalAtlas f (T.chart_mem_maximalAtlas a)
  exists_mem_chart_source p := by
    obtain ⟨a, ha⟩ := T.exists_mem_chart_source (f p)
    exact ⟨a, Set.mem_univ _, ha⟩
  chart_target_eq_univ a := by simp [T.chart_target_eq_univ a]
  symm_mem_source_iff_ne_zero a b hab y := by
    have := T.symm_mem_source_iff_ne_zero a b hab y
    simpa using this
  transition_eq_quaternionNegInv a b hab y hy := by
    have := T.transition_eq_quaternionNegInv a b hab y hy
    simpa using this

end FourSphereCharts
open FourSphereCharts

theorem sphereHasInversionCharts : SphereHasInversionCharts := by
  intro X _ _ _ ⟨f⟩
  exact ⟨comapDiffeomorph f (sphereInversionCharts northPole)⟩

instance instFactSphereHasInversionCharts : Fact SphereHasInversionCharts := ⟨sphereHasInversionCharts⟩

end MonopoleEquations
