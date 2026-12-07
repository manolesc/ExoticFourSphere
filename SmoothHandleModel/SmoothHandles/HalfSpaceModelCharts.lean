import SmoothHandleModel.SmoothHandles.StandardHandle

open scoped Manifold ContDiff Topology
open Set Function Topology Metric

noncomputable section

namespace SmoothHandleModel

open ClassicalDifferentialTopology.ClassicalTopology

@[nolint unusedArguments]
def AsHalfSpaceManifold (k : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M] : Type := M

namespace AsHalfSpaceManifold

variable {k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M]

instance instTopologicalSpace : TopologicalSpace (AsHalfSpaceManifold k M) := inferInstanceAs (TopologicalSpace M)
instance instT2Space [T2Space M] : T2Space (AsHalfSpaceManifold k M) := inferInstanceAs (T2Space M)
instance instCompactSpace [CompactSpace M] : CompactSpace (AsHalfSpaceManifold k M) := inferInstanceAs (CompactSpace M)

def toHalfSpaceManifold (x : M) : AsHalfSpaceManifold k M := x
def ofHalfSpaceManifold (x : AsHalfSpaceManifold k M) : M := x
@[simp] lemma ofHalfSpaceManifold_toHalfSpaceManifold (x : M) : ofHalfSpaceManifold (toHalfSpaceManifold (k := k) x) = x := rfl
@[simp] lemma toHalfSpaceManifold_ofHalfSpaceManifold (x : AsHalfSpaceManifold k M) : toHalfSpaceManifold (ofHalfSpaceManifold x) = x := rfl
lemma continuous_toHalfSpaceManifold : Continuous (toHalfSpaceManifold (k := k) (M := M)) := continuous_id
lemma continuous_ofHalfSpaceManifold : Continuous (ofHalfSpaceManifold (k := k) (M := M)) := continuous_id

def homeomorph : M ≃ₜ AsHalfSpaceManifold k M where
  toFun := toHalfSpaceManifold
  invFun := ofHalfSpaceManifold
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toHalfSpaceManifold
  continuous_invFun := continuous_ofHalfSpaceManifold

lemma exists_pos_ball_subset_chart_target (x : M) : ∃ ρ > 0, ball (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x x) ρ ⊆
    (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).target :=
  Metric.isOpen_iff.1 (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).open_target _
    (mem_chart_target (EuclideanSpace ℝ (Fin (k + 1))) x)

def chartBallRadius (x : M) : ℝ := (exists_pos_ball_subset_chart_target (k := k) x).choose
lemma chartBallRadius_pos (x : M) : 0 < chartBallRadius (k := k) x := (exists_pos_ball_subset_chart_target (k := k) x).choose_spec.1
lemma ball_chartBallRadius_subset (x : M) : ball (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x x) (chartBallRadius (k := k) x) ⊆
    (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).target := (exists_pos_ball_subset_chart_target (k := k) x).choose_spec.2

def scaleToChartBall (x : M) (y : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  chartAt (EuclideanSpace ℝ (Fin (k + 1))) x x + (4 * chartBallRadius (k := k) x / 3) • y

def scaleFromChartBall (x : M) (z : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  (4 * chartBallRadius (k := k) x / 3)⁻¹ • (z - chartAt (EuclideanSpace ℝ (Fin (k + 1))) x x)

lemma four_mul_chartBallRadius_div_three_pos (x : M) : 0 < 4 * chartBallRadius (k := k) x / 3 := by
  have := chartBallRadius_pos (k := k) x; positivity

lemma scaleToChartBall_scaleFromChartBall (x : M) (z : EuclideanSpace ℝ (Fin (k + 1))) : scaleToChartBall x (scaleFromChartBall (k := k) x z) = z := by
  simp only [scaleToChartBall, scaleFromChartBall, smul_smul, mul_inv_cancel₀ (four_mul_chartBallRadius_div_three_pos x).ne', one_smul, add_sub_cancel]

lemma scaleFromChartBall_scaleToChartBall (x : M) (y : EuclideanSpace ℝ (Fin (k + 1))) : scaleFromChartBall x (scaleToChartBall (k := k) x y) = y := by
  simp only [scaleToChartBall, scaleFromChartBall, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (four_mul_chartBallRadius_div_three_pos x).ne', one_smul]

lemma scaleToChartBall_mem_ball {x : M} {y : EuclideanSpace ℝ (Fin (k + 1))}
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4)) :
    scaleToChartBall (k := k) x y ∈ ball (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x x) (chartBallRadius (k := k) x) := by
  rw [mem_ball, scaleToChartBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (four_mul_chartBallRadius_div_three_pos x)]
  rw [mem_ball_zero_iff] at hy
  have := chartBallRadius_pos (k := k) x
  nlinarith

lemma scaleFromChartBall_mem_ball {x : M} {z : EuclideanSpace ℝ (Fin (k + 1))}
    (hz : z ∈ ball (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x x) (chartBallRadius (k := k) x)) :
    scaleFromChartBall (k := k) x z ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) (3 / 4) := by
  rw [mem_ball_zero_iff, scaleFromChartBall, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (four_mul_chartBallRadius_div_three_pos x)),
    inv_mul_lt_iff₀ (four_mul_chartBallRadius_div_three_pos x)]
  rw [mem_ball, dist_eq_norm] at hz
  have := chartBallRadius_pos (k := k) x
  nlinarith

lemma contDiff_scaleToChartBall (x : M) : ContDiff ℝ ∞ (scaleToChartBall (k := k) x) :=
  contDiff_const.add (contDiff_id.const_smul _)
lemma contDiff_scaleFromChartBall (x : M) : ContDiff ℝ ∞ (scaleFromChartBall (k := k) x) :=
  (contDiff_id.sub contDiff_const).const_smul _

def localParametrization (x : M) (y : OpenBallThreeQuarters k) : AsHalfSpaceManifold k M :=
  (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).symm (scaleToChartBall (k := k) x (y : EuclideanSpace ℝ (Fin (k + 1))))

lemma scaleToChartBall_coe_mem_target (x : M) (y : OpenBallThreeQuarters k) :
    scaleToChartBall (k := k) x (y : EuclideanSpace ℝ (Fin (k + 1))) ∈ (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).target :=
  ball_chartBallRadius_subset x (scaleToChartBall_mem_ball y.2)

lemma localParametrization_mem_source (x : M) (y : OpenBallThreeQuarters k) :
    (localParametrization x y : M) ∈ (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).source :=
  (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).map_target (scaleToChartBall_coe_mem_target x y)

lemma chartAt_localParametrization (x : M) (y : OpenBallThreeQuarters k) :
    chartAt (EuclideanSpace ℝ (Fin (k + 1))) x (ofHalfSpaceManifold (localParametrization x y)) =
      scaleToChartBall (k := k) x (y : EuclideanSpace ℝ (Fin (k + 1))) :=
  (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).right_inv (scaleToChartBall_coe_mem_target x y)

lemma range_localParametrization (x : M) : range (localParametrization (k := k) x) =
    toHalfSpaceManifold '' ((chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).symm ''
      ball (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x x) (chartBallRadius (k := k) x)) := by
  ext z; constructor
  · rintro ⟨y, rfl⟩; exact ⟨_, ⟨_, scaleToChartBall_mem_ball y.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨scaleFromChartBall x w, scaleFromChartBall_mem_ball hw⟩, by
      show (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).symm (scaleToChartBall x (scaleFromChartBall x w)) = _
      rw [scaleToChartBall_scaleFromChartBall]; rfl⟩

lemma mem_range_localParametrization_self (x : M) : toHalfSpaceManifold x ∈ range (localParametrization (k := k) x) := by
  rw [range_localParametrization]
  exact ⟨x, ⟨_, mem_ball_self (chartBallRadius_pos x),
    (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).left_inv (mem_chart_source (EuclideanSpace ℝ (Fin (k + 1))) x)⟩, rfl⟩

lemma injective_localParametrization (x : M) : Injective (localParametrization (k := k) x) := by
  intro y y' h
  have := congrArg (fun z => scaleFromChartBall (k := k) x (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x (ofHalfSpaceManifold z))) h
  simp only [chartAt_localParametrization, scaleFromChartBall_scaleToChartBall] at this
  exact Subtype.ext this

lemma isOpenEmbedding_localParametrization (x : M) : IsOpenEmbedding (localParametrization (k := k) x) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (injective_localParametrization x) fun U hU => ?_
  · exact (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).continuousOn_symm.comp_continuous
      ((contDiff_scaleToChartBall x).continuous.comp continuous_subtype_val) (scaleToChartBall_coe_mem_target x)
  · have h1 : IsOpen ((fun y : OpenBallThreeQuarters k => scaleToChartBall (k := k) x (y : EuclideanSpace ℝ (Fin (k + 1)))) '' U) := by
      have hh : IsOpenEmbedding (fun y : OpenBallThreeQuarters k => scaleToChartBall (k := k) x (y : EuclideanSpace ℝ (Fin (k + 1)))) :=
        ((Homeomorph.addLeft (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x x)).isOpenEmbedding.comp
          (Homeomorph.smulOfNeZero (4 * chartBallRadius (k := k) x / 3) (four_mul_chartBallRadius_div_three_pos x).ne').isOpenEmbedding).comp
          isOpen_ball.isOpenEmbedding_subtypeVal
      exact hh.isOpenMap U hU
    have h2 := (chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).symm.isOpen_image_of_subset_source h1 (by
      rintro _ ⟨y, -, rfl⟩
      rw [(chartAt (EuclideanSpace ℝ (Fin (k + 1))) x).symm_source]
      exact scaleToChartBall_coe_mem_target x y)
    rwa [← image_comp] at h2

variable [IsManifold (𝓡 (k + 1)) ∞ M]

def smoothPiece (x : M) : OpenSmoothPiece (𝓡∂ (k + 1)) (AsHalfSpaceManifold k M) :=
  ⟨OpenBallThreeQuarters k, localParametrization x, isOpenEmbedding_localParametrization x⟩

lemma contMDiffOn_smoothPiece_invFun_comp_embedding (i j : M) :
    ContMDiffOn (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞ ((smoothPiece (k := k) j).invFun ∘ (smoothPiece (k := k) i).embedding)
      ((smoothPiece (k := k) i).embedding ⁻¹' range (smoothPiece (k := k) j).embedding) := by
  set S := (smoothPiece (k := k) i).embedding ⁻¹' range (smoothPiece (k := k) j).embedding with hS
  have hmem : ∀ y ∈ S, ofHalfSpaceManifold (localParametrization (k := k) i y) ∈ (chartAt (EuclideanSpace ℝ (Fin (k + 1))) j).source ∧
      chartAt (EuclideanSpace ℝ (Fin (k + 1))) j (ofHalfSpaceManifold (localParametrization (k := k) i y)) ∈
        ball (chartAt (EuclideanSpace ℝ (Fin (k + 1))) j j) (chartBallRadius (k := k) j) := by
    rintro y ⟨y', hy'⟩
    have he : localParametrization (k := k) j (y' : OpenBallThreeQuarters k) = localParametrization i y := hy'
    rw [← he]
    exact ⟨localParametrization_mem_source j y', by
      rw [chartAt_localParametrization (k := k) j (y' : OpenBallThreeQuarters k)]; exact scaleToChartBall_mem_ball y'.2⟩
  have hform : ContMDiffOn (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) ∞
      (fun y : OpenBallThreeQuarters k => OpenBallThreeQuarters.restrictToBall (k := k) (scaleFromChartBall (k := k) j
        (chartAt (EuclideanSpace ℝ (Fin (k + 1))) j ((chartAt (EuclideanSpace ℝ (Fin (k + 1))) i).symm
          (scaleToChartBall (k := k) i (y : EuclideanSpace ℝ (Fin (k + 1)))))))) S := by
    have h1 : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
        (fun y : OpenBallThreeQuarters k => scaleToChartBall (k := k) i (y : EuclideanSpace ℝ (Fin (k + 1)))) :=
      (contDiff_scaleToChartBall i).contMDiff.comp OpenBallThreeQuarters.contMDiff_subtypeVal
    have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1)) ∞
        (chartAt (EuclideanSpace ℝ (Fin (k + 1))) i).symm (chartAt (EuclideanSpace ℝ (Fin (k + 1))) i).target :=
      contMDiffOn_chart_symm
    have h3 : ContMDiffOn (𝓡 (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
        (chartAt (EuclideanSpace ℝ (Fin (k + 1))) j) (chartAt (EuclideanSpace ℝ (Fin (k + 1))) j).source :=
      contMDiffOn_chart
    have h4 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
        (scaleFromChartBall (k := k) j) := (contDiff_scaleFromChartBall j).contMDiff
    have h12 : ContMDiffOn (𝓡∂ (k + 1)) (𝓡 (k + 1)) ∞
        (fun y : OpenBallThreeQuarters k => (chartAt (EuclideanSpace ℝ (Fin (k + 1))) i).symm
          (scaleToChartBall (k := k) i (y : EuclideanSpace ℝ (Fin (k + 1))))) univ :=
      h2.comp h1.contMDiffOn fun y _ => scaleToChartBall_coe_mem_target i y
    have h123 : ContMDiffOn (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
        (fun y : OpenBallThreeQuarters k => chartAt (EuclideanSpace ℝ (Fin (k + 1))) j
          ((chartAt (EuclideanSpace ℝ (Fin (k + 1))) i).symm
            (scaleToChartBall (k := k) i (y : EuclideanSpace ℝ (Fin (k + 1)))))) S :=
      h3.comp (h12.mono (subset_univ _)) fun y hy => (hmem y hy).1
    exact OpenBallThreeQuarters.contMDiffOn_restrictToBall.comp (h4.comp_contMDiffOn h123)
      fun y hy => scaleFromChartBall_mem_ball (hmem y hy).2
  refine hform.congr fun y hy => ?_
  have hmem' := hmem y hy
  set y' : OpenBallThreeQuarters k := ⟨scaleFromChartBall (k := k) j (chartAt (EuclideanSpace ℝ (Fin (k + 1))) j
    ((chartAt (EuclideanSpace ℝ (Fin (k + 1))) i).symm (scaleToChartBall (k := k) i (y : EuclideanSpace ℝ (Fin (k + 1)))))),
    scaleFromChartBall_mem_ball hmem'.2⟩ with hy'
  have he : localParametrization (k := k) j y' = localParametrization i y := by
    show (chartAt (EuclideanSpace ℝ (Fin (k + 1))) j).symm (scaleToChartBall j (scaleFromChartBall j _)) = _
    rw [scaleToChartBall_scaleFromChartBall]; exact (chartAt (EuclideanSpace ℝ (Fin (k + 1))) j).left_inv hmem'.1
  show (smoothPiece (k := k) j).invFun (localParametrization i y) = OpenBallThreeQuarters.restrictToBall _
  rw [← he]
  have hinv : (smoothPiece (k := k) j).invFun (localParametrization (k := k) j y') = y' := (smoothPiece (k := k) j).invFun_embedding y'
  rw [hinv]
  apply Subtype.ext
  exact (OpenBallThreeQuarters.coe_restrictToBall (scaleFromChartBall_mem_ball hmem'.2)).symm

def smoothOpenCover : SmoothOpenCover (𝓡∂ (k + 1)) (AsHalfSpaceManifold k M) where
  indexType := M
  piece := smoothPiece
  exists_mem_range x := ⟨ofHalfSpaceManifold x, mem_range_localParametrization_self (ofHalfSpaceManifold x)⟩
  contMDiffOn_transition := contMDiffOn_smoothPiece_invFun_comp_embedding

instance instChartedSpaceHalfSpace : ChartedSpace (EuclideanHalfSpace (k + 1)) (AsHalfSpaceManifold k M) :=
  (smoothOpenCover (k := k) (M := M)).chartedSpace
instance instIsManifoldHalfSpace : IsManifold (𝓡∂ (k + 1)) ∞ (AsHalfSpaceManifold k M) :=
  (smoothOpenCover (k := k) (M := M)).isManifold

lemma isOpenSmoothEmbedding_localParametrization (x : M) : IsDiffeomorphismOntoOpen (𝓡∂ (k + 1)) (localParametrization (k := k) x) :=
  IsDiffeomorphismOntoOpen.smoothOpenCover_embedding smoothOpenCover x

theorem boundary_eq_empty : (𝓡∂ (k + 1)).boundary (AsHalfSpaceManifold k M) = ∅ := by
  ext z
  simp only [mem_empty_iff_false, iff_false]
  obtain ⟨y, hy⟩ := mem_range_localParametrization_self (k := k) (ofHalfSpaceManifold z)
  have hz : localParametrization (k := k) (ofHalfSpaceManifold z) y = z := hy
  rw [← hz, (isOpenSmoothEmbedding_localParametrization (ofHalfSpaceManifold z)).apply_mem_boundary_iff, OpenBallThreeQuarters.boundary_eq_empty]
  exact id

end AsHalfSpaceManifold

end SmoothHandleModel

end
