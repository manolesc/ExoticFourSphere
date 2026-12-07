import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.NormalizedInwardField
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.OneSidedLocalFlow
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
set_option backward.isDefEq.respectTransparency false

open scoped Topology Manifold ContDiff Bundle
open Set Function Filter
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad (halfSpace halfSpace_eq_range)

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

def vectorFieldInChart (p : W) (Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ((extChartAt (𝓡∂ (n + 1)).tangent (⟨p, Y p⟩ : TangentBundle (𝓡∂ (n + 1)) W))
    ⟨(extChartAt (𝓡∂ (n + 1)) p).symm y, Y ((extChartAt (𝓡∂ (n + 1)) p).symm y)⟩).2

variable {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {p : W}

lemma vectorFieldInChart_eq_tangentCoordChange (y : EuclideanSpace ℝ (Fin (n + 1))) :
    vectorFieldInChart p Y y = tangentCoordChange (𝓡∂ (n + 1)) ((extChartAt (𝓡∂ (n + 1)) p).symm y) p
      ((extChartAt (𝓡∂ (n + 1)) p).symm y) (Y ((extChartAt (𝓡∂ (n + 1)) p).symm y)) := rfl

lemma vectorFieldInChart_apply_extChartAt {z : W} (hz : z ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source) :
    vectorFieldInChart p Y (extChartAt (𝓡∂ (n + 1)) p z) =
      tangentCoordChange (𝓡∂ (n + 1)) z p z (Y z) := by
  rw [vectorFieldInChart_eq_tangentCoordChange, (extChartAt (𝓡∂ (n + 1)) p).left_inv (by rwa [extChartAt_source])]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma extChartAt_target_eq (p : W) : (extChartAt (𝓡∂ (n + 1)) p).target =
    (𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) p).target ∩ halfSpace (n + 1) := by
  rw [extChartAt, OpenPartialHomeomorph.extend_target, halfSpace_eq_range]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma isOpen_symm_preimage_target (p : W) :
    IsOpen ((𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) p).target) :=
  (chartAt _ p).open_target.preimage (𝓡∂ (n + 1)).continuous_symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma extChartAt_self_mem_symm_preimage_target (p : W) :
    extChartAt (𝓡∂ (n + 1)) p p ∈ (𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) p).target := by
  have h := mem_extChartAt_target (I := 𝓡∂ (n + 1)) p
  rw [extChartAt_target_eq] at h
  exact h.1

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma extChartAt_self_mem_halfSpace (p : W) : extChartAt (𝓡∂ (n + 1)) p p ∈ halfSpace (n + 1) := by
  have h := mem_extChartAt_target (I := 𝓡∂ (n + 1)) p
  rw [extChartAt_target_eq] at h
  exact h.2

theorem contDiffOn_vectorFieldInChart
    (hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ (n + 1)) W))) (p : W) :
    ContDiffOn ℝ ∞ (vectorFieldInChart p Y) (extChartAt (𝓡∂ (n + 1)) p).target := by
  have h := (contMDiff_iff.mp hY).2 p (⟨p, Y p⟩ : TangentBundle (𝓡∂ (n + 1)) W)
  refine h.snd.mono fun y hy => ⟨hy, ?_⟩
  change (⟨(extChartAt (𝓡∂ (n + 1)) p).symm y, Y ((extChartAt (𝓡∂ (n + 1)) p).symm y)⟩ :
      TangentBundle (𝓡∂ (n + 1)) W) ∈
    (extChartAt (𝓡∂ (n + 1)).tangent (⟨p, Y p⟩ : TangentBundle (𝓡∂ (n + 1)) W)).source
  rw [extChartAt_source, TangentBundle.mem_chart_source_iff]
  have := (extChartAt (𝓡∂ (n + 1)) p).map_target hy
  rwa [extChartAt_source] at this

theorem contDiffOn_vectorFieldInChart_inter_halfSpace
    (hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ (n + 1)) W))) (p : W) :
    ContDiffOn ℝ ∞ (vectorFieldInChart p Y)
      ((𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) p).target ∩ halfSpace (n + 1)) := by
  rw [← extChartAt_target_eq]; exact contDiffOn_vectorFieldInChart hY p

theorem exists_isOpen_contDiffOn_vectorFieldInChart
    (hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ (n + 1)) W))) (p : W) :
    ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen U ∧ extChartAt (𝓡∂ (n + 1)) p p ∈ U ∧
      U ∩ halfSpace (n + 1) = (extChartAt (𝓡∂ (n + 1)) p).target ∧
      ContDiffOn ℝ 1 (vectorFieldInChart p Y) (U ∩ halfSpace (n + 1)) :=
  ⟨_, isOpen_symm_preimage_target p, extChartAt_self_mem_symm_preimage_target p,
    (extChartAt_target_eq p).symm,
    (contDiffOn_vectorFieldInChart_inter_halfSpace hY p).of_le (by exact_mod_cast le_top)⟩

lemma extChartAt_symm_mem_boundary_iff {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) p).target) :
    (extChartAt (𝓡∂ (n + 1)) p).symm y ∈ (𝓡∂ (n + 1)).boundary W ↔ y 0 = 0 := by
  rw [← extChartAt_apply_zero_eq_zero_iff ((extChartAt (𝓡∂ (n + 1)) p).map_target hy),
    (extChartAt (𝓡∂ (n + 1)) p).right_inv hy]

theorem hasDerivWithinAt_extChartAt_comp {γ : ℝ → W} {s : Set ℝ} {t : ℝ}
    {v : TangentSpace (𝓡∂ (n + 1)) (γ t)}
    (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ s t ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hsrc : γ t ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source) :
    HasDerivWithinAt (extChartAt (𝓡∂ (n + 1)) p ∘ γ)
      (tangentCoordChange (𝓡∂ (n + 1)) (γ t) p (γ t) v) s t := by
  have h1 : HasFDerivWithinAt (extChartAt (𝓡∂ (n + 1)) (γ t) ∘ γ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) s t := by
    have := hγ.2
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, preimage_id_eq, id_eq, ModelWithCorners.range_eq_univ,
      inter_univ, comp_id] using this
  have hsrc' : γ t ∈ (extChartAt (𝓡∂ (n + 1)) (γ t)).source ∩ (extChartAt (𝓡∂ (n + 1)) p).source :=
    ⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩
  have hT := hasFDerivWithinAt_tangentCoordChange hsrc'
  have hm : MapsTo (extChartAt (𝓡∂ (n + 1)) (γ t) ∘ γ) s (range (𝓡∂ (n + 1))) :=
    fun t' _ => mem_range_self (chartAt (EuclideanHalfSpace (n + 1)) (γ t) (γ t'))
  have hcomp := hT.comp t h1 hm
  have hev : ∀ᶠ t' in 𝓝[s] t, γ t' ∈ (extChartAt (𝓡∂ (n + 1)) (γ t)).source :=
    hγ.1.preimage_mem_nhdsWithin ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
  have hfin : HasFDerivWithinAt (extChartAt (𝓡∂ (n + 1)) p ∘ γ)
      ((tangentCoordChange (𝓡∂ (n + 1)) (γ t) p (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight v)) s t :=
    hcomp.congr_of_eventuallyEq
      (by filter_upwards [hev] with t' ht'
          simp only [comp_apply, (extChartAt (𝓡∂ (n + 1)) (γ t)).left_inv ht'])
      (by simp only [comp_apply, extChartAt_to_inv])
  have hval : ((tangentCoordChange (𝓡∂ (n + 1)) (γ t) p (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 1 =
      tangentCoordChange (𝓡∂ (n + 1)) (γ t) p (γ t) v :=
    congrArg (tangentCoordChange (𝓡∂ (n + 1)) (γ t) p (γ t)) (one_smul ℝ v)
  rw [← hval]
  exact hfin.hasDerivWithinAt

theorem hasDerivAt_extChartAt_comp_of_hasMFDerivAt {γ : ℝ → W} {t : ℝ}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (γ t))))
    (hsrc : γ t ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source) :
    HasDerivAt (extChartAt (𝓡∂ (n + 1)) p ∘ γ) (vectorFieldInChart p Y (extChartAt (𝓡∂ (n + 1)) p (γ t))) t := by
  rw [vectorFieldInChart_apply_extChartAt hsrc, ← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_extChartAt_comp hγ.hasMFDerivWithinAt hsrc

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
theorem hasDerivAt_comp_directionalDeriv_of_hasMFDerivAt {β : W → ℝ} {γ : ℝ → W} {t : ℝ}
    {v : TangentSpace (𝓡∂ (n + 1)) (γ t)}
    (hβ : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) β (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivAt (β ∘ γ) (directionalDeriv β (γ t) v) t := by
  have h := (hβ.hasMFDerivAt.comp t hγ).hasFDerivAt.hasDerivAt
  have hval : ((mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) β (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 1 =
      directionalDeriv β (γ t) v := congrArg (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) β (γ t)) (one_smul ℝ v)
  rw [← hval]; exact h

theorem exists_isOpen_vectorFieldInChart_apply_zero_ge
    (hY : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ (n + 1)) W)))
    {z : W} (hYz : 0 < normalCoord (Y z)) :
    ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen U ∧ extChartAt (𝓡∂ (n + 1)) z z ∈ U ∧
      U ∩ halfSpace (n + 1) ⊆ (extChartAt (𝓡∂ (n + 1)) z).target ∧
      ∃ c > (0 : ℝ), ∀ y ∈ U ∩ halfSpace (n + 1), c ≤ (vectorFieldInChart z Y y) 0 := by
  have h0 : (vectorFieldInChart z Y (extChartAt (𝓡∂ (n + 1)) z z)) 0 = normalCoord (Y z) := by
    rw [vectorFieldInChart_apply_extChartAt (mem_chart_source _ z),
      tangentCoordChange_self (mem_extChartAt_source z)]
    rfl
  have hcont : ContinuousWithinAt (fun y => (vectorFieldInChart z Y y) 0)
      ((extChartAt (𝓡∂ (n + 1)) z).target) (extChartAt (𝓡∂ (n + 1)) z z) :=
    ((PiLp.continuous_apply 2 _ 0).continuousAt).comp_continuousWithinAt
      ((contDiffOn_vectorFieldInChart hY z).continuousOn _ (mem_extChartAt_target z))
  have hev : ∀ᶠ y in 𝓝[(extChartAt (𝓡∂ (n + 1)) z).target] (extChartAt (𝓡∂ (n + 1)) z z),
      normalCoord (Y z) / 2 < (vectorFieldInChart z Y y) 0 :=
    hcont (Ioi_mem_nhds (by
      show normalCoord (Y z) / 2 < (vectorFieldInChart z Y (extChartAt (𝓡∂ (n + 1)) z z)) 0
      rw [h0]; linarith))
  obtain ⟨V, hV, hVopen, hzV⟩ := eventually_nhdsWithin_iff.1 hev |> eventually_nhds_iff.1
  refine ⟨V ∩ (𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) z).target,
    hVopen.inter (isOpen_symm_preimage_target z), ⟨hzV, extChartAt_self_mem_symm_preimage_target z⟩,
    fun y hy => by rw [extChartAt_target_eq]; exact ⟨hy.1.2, hy.2⟩, normalCoord (Y z) / 2, by linarith,
    fun y hy => ?_⟩
  have hyt : y ∈ (extChartAt (𝓡∂ (n + 1)) z).target := by
    rw [extChartAt_target_eq]; exact ⟨hy.1.2, hy.2⟩
  exact (hV y hy.1.1 hyt).le

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
theorem mem_interior_extChartAt_target {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ (extChartAt (𝓡∂ (n + 1)) p).target) (hy0 : 0 < y 0) :
    y ∈ interior (extChartAt (𝓡∂ (n + 1)) p).target := by
  rw [extChartAt_target_eq] at hy ⊢
  refine mem_interior.2 ⟨(𝓡∂ (n + 1)).symm ⁻¹' (chartAt _ p).target ∩ {w | 0 < w 0},
    fun w hw => ⟨hw.1, show 0 ≤ w 0 from le_of_lt hw.2⟩,
    (isOpen_symm_preimage_target p).inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)),
    hy.1, hy0⟩

theorem extChartAt_apply_zero_pos_iff {w : W} (hw : w ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source) :
    0 < (extChartAt (𝓡∂ (n + 1)) p w) 0 ↔ w ∈ (𝓡∂ (n + 1)).interior W := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff,
    ← extChartAt_apply_zero_eq_zero_iff (by rwa [extChartAt_source])]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (extChartAt_apply_zero_nonneg p w) (Ne.symm h)⟩

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
