import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CocycleBundleSections
open _root_.MonopoleEquations.Frame
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem eq_of_comp_left_eq_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) {A B : RealFourSpace →L[ℝ] RealFourSpace}
    (h : L ∘L A = L ∘L B) : A = B := by
  obtain ⟨M, rfl⟩ := hL
  ext1 v
  have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T v) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at this
  exact M.injective this

theorem transitionRotation_self (hA : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    G.transitionRotation a a x = 1 := by
  have hx' : x ∈ 𝒜.overlap a a := by rw [hA.overlap_self]; exact hx
  have hψ : 𝒜.transition a a =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem ((hA.isOpen_chartTarget a).mem_nhds hx) fun y hy => hA.transition_self a y hy
  have hd : fderiv ℝ (𝒜.transition a a) x = ContinuousLinearMap.id ℝ RealFourSpace := by
    rw [hψ.fderiv_eq, fderiv_id]
  have heq := (G.frame_isLocalIsometry a a).fderiv_comp_frame_eq x hx'
  rw [hd, hA.transition_self a x hx] at heq
  apply eq_of_comp_left_eq_of_isInvertible ((G.frame_isSmoothOn a).isInvertible x hx)
  rw [← heq]
  ext1 v; rfl

theorem transitionRotation_mul_transitionRotation (hA : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) (a b c : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) :
    G.transitionRotation b c (𝒜.transition a b x) * G.transitionRotation a b x = G.transitionRotation a c x := by
  obtain ⟨hab, hac⟩ := hx
  have hy : 𝒜.transition a b x ∈ 𝒜.overlap b c := hA.transition_mem_overlap_of_mem_inter a b c x ⟨hab, hac⟩
  have hψ : 𝒜.transition a c =ᶠ[𝓝 x] (𝒜.transition b c ∘ 𝒜.transition a b) :=
    Filter.eventually_of_mem ((hA.isOpen_overlap a b).mem_nhds hab) fun z hz => (hA.transition_transition a b c z hz).symm
  have d1 : DifferentiableAt ℝ (𝒜.transition a b) x :=
    ((hA.contDiffOn_transition a b).differentiableOn (by simp)).differentiableAt
      ((hA.isOpen_overlap a b).mem_nhds hab)
  have d2 : DifferentiableAt ℝ (𝒜.transition b c) (𝒜.transition a b x) :=
    ((hA.contDiffOn_transition b c).differentiableOn (by simp)).differentiableAt
      ((hA.isOpen_overlap b c).mem_nhds hy)
  have hd : fderiv ℝ (𝒜.transition a c) x = fderiv ℝ (𝒜.transition b c) (𝒜.transition a b x) ∘L fderiv ℝ (𝒜.transition a b) x := by
    rw [hψ.fderiv_eq, fderiv_comp x d2 d1]
  have e1 := (G.frame_isLocalIsometry a b).fderiv_comp_frame_eq x hab
  have e2 := (G.frame_isLocalIsometry b c).fderiv_comp_frame_eq _ hy
  have e3 := (G.frame_isLocalIsometry a c).fderiv_comp_frame_eq x hac
  have hyx : 𝒜.transition b c (𝒜.transition a b x) = 𝒜.transition a c x := hA.transition_transition a b c x hab
  rw [hyx] at e2
  apply eq_of_comp_left_eq_of_isInvertible ((G.frame_isSmoothOn c).isInvertible _ ((G.frame_isLocalIsometry a c).mapsTo hac))
  rw [← e3, hd, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ← e2,
    ContinuousLinearMap.comp_assoc, ← e1, ContinuousLinearMap.comp_assoc]

theorem contDiffOn_cotangentTensorMap {U : Set RealFourSpace} {O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace} {κ : RealFourSpace → W →L[ℝ] W'}
    (hO : ContDiffOn ℝ ∞ O U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun x => pullbackTensorMap (O x) (κ x)) U := by
  unfold pullbackTensorMap
  apply contDiffOn_piLpCLM
  intro i
  refine ContDiffOn.sum fun j _ => ?_
  exact ContDiffOn.smul ((contDiffOn_piLp_iff.mp (hO.clm_apply contDiffOn_const)) j)
    (hκ.clm_comp contDiffOn_const)

theorem contDiffOn_iteratedTensorMap (k : ℕ) {U : Set RealFourSpace} {O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace} {κ : RealFourSpace → W →L[ℝ] W'}
    (hO : ContDiffOn ℝ ∞ O U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun x => iteratedTensorMap k (O x) (κ x)) U := by
  unfold iteratedTensorMap
  apply contDiffOn_piLpCLM
  intro I
  refine ContDiffOn.sum fun J _ => ?_
  refine ContDiffOn.smul (𝕜' := ℝ) ?_ (hκ.clm_comp (contDiffOn_const (c := piLpProj W J)))
  exact contDiffOn_prod (t := Finset.univ)
    (f := fun a y => O y (EuclideanSpace.single (I a) 1) (J a)) fun a _ => (contDiffOn_piLp_iff.mp (hO.clm_apply contDiffOn_const)) (J a)

theorem cotangentTensorMap_one_one : pullbackTensorMap (1 : RealFourSpace →L[ℝ] RealFourSpace) (1 : W →L[ℝ] W) = 1 := by
  ext1 w; refine PiLp.ext fun i => ?_
  rw [cotangentTensorMap_one_apply]; rfl

theorem iteratedTensorMap_one_one (k : ℕ) : iteratedTensorMap k (1 : RealFourSpace →L[ℝ] RealFourSpace) (1 : W →L[ℝ] W) = 1 := by
  ext1 w; refine PiLp.ext fun I => ?_
  rw [iteratedTensorMap_one_apply]; rfl

end CocycleBundleSections
end MonopoleEquations
