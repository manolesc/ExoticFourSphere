import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale

open scoped Topology ContDiff RealInnerProductSpace Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem mem_overlap_self {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : x ∈ 𝒜.overlap a a :=
  ⟨hx, (𝒜.chart a).map_target hx⟩

theorem transition_self_apply {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : 𝒜.transition a a x = x :=
  (𝒜.chart a).right_inv hx

theorem transition_mem_overlap_symm {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.overlap b a := by
  refine ⟨(𝒜.chart b).map_source hx.2, ?_⟩
  show (𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x)) ∈ (𝒜.chart a).source
  rw [(𝒜.chart b).left_inv hx.2]
  exact (𝒜.chart a).map_target hx.1

theorem transition_mem_overlap_of_mem {a b c : Fin 𝒜.numCharts} {x : RealFourSpace} (hab : x ∈ 𝒜.overlap a b) (hac : x ∈ 𝒜.overlap a c) :
    𝒜.transition a b x ∈ 𝒜.overlap b c := by
  refine ⟨(𝒜.chart b).map_source hab.2, ?_⟩
  show (𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x)) ∈ (𝒜.chart c).source
  rw [(𝒜.chart b).left_inv hab.2]
  exact hac.2

theorem transition_transition {a b c : Fin 𝒜.numCharts} {x : RealFourSpace} (hab : x ∈ 𝒜.overlap a b) :
    𝒜.transition b c (𝒜.transition a b x) = 𝒜.transition a c x := by
  show (𝒜.chart c) ((𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x))) = (𝒜.chart c) ((𝒜.chart a).symm x)
  rw [(𝒜.chart b).left_inv hab.2]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem mul_swap_transition_eq_one {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    κ a b x * κ b a (𝒜.transition a b x) = 1 ∧ κ b a (𝒜.transition a b x) * κ a b x = 1 := by
  have hy := transition_mem_overlap_symm hx
  constructor
  · rw [hκ.mul_comp_eq a b a x ⟨hx, mem_overlap_self hx.1⟩, hκ.apply_self_eq_one a x hx.1]
  · have := hκ.mul_comp_eq b a b _ ⟨hy, mem_overlap_self hy.1⟩
    rw [transition_transition hx, transition_self_apply hx.1, hκ.apply_self_eq_one b _ hy.1] at this
    exact this

end

section
variable (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

abbrev HomColumns := PiLp 2 (fun _ : Fin (Module.finrank ℝ W) => W')
def toColumns : (W →L[ℝ] W') →L[ℝ] HomColumns W W' :=
  piLpCLM fun i => ContinuousLinearMap.apply ℝ W' (stdOrthonormalBasis ℝ W i)
def ofColumns : HomColumns W W' →L[ℝ] (W →L[ℝ] W') :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ W W' (innerSL ℝ (stdOrthonormalBasis ℝ W i)) ∘L piLpProj W' i
def leftRightCompL (A : W' →L[ℝ] W') (B : W →L[ℝ] W) : (W →L[ℝ] W') →L[ℝ] (W →L[ℝ] W') :=
  ((ContinuousLinearMap.compL ℝ W W W').flip B).comp (ContinuousLinearMap.compL ℝ W W' W' A)

variable {W W'}

theorem ofColumns_apply (c : HomColumns W W') (v : W) :
    ofColumns W W' c v = ∑ i, ⟪stdOrthonormalBasis ℝ W i, v⟫ • c i := by
  simp [ofColumns]

theorem toColumns_apply (T : W →L[ℝ] W') (i : Fin (Module.finrank ℝ W)) :
    toColumns W W' T i = T (stdOrthonormalBasis ℝ W i) := rfl

theorem leftRightCompL_apply (A : W' →L[ℝ] W') (B : W →L[ℝ] W) (T : W →L[ℝ] W') (v : W) :
    leftRightCompL W W' A B T v = A (T (B v)) := rfl

theorem ofColumns_toColumns (T : W →L[ℝ] W') : ofColumns W W' (toColumns W W' T) = T := by
  ext1 v
  rw [ofColumns_apply]
  simp only [toColumns_apply, ← map_smul, ← map_sum]
  rw [(stdOrthonormalBasis ℝ W).sum_repr' v]

theorem toColumns_ofColumns (c : HomColumns W W') : toColumns W W' (ofColumns W W' c) = c := by
  ext i
  rw [toColumns_apply, ofColumns_apply]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ W).orthonormal.1 i]; simp
  · intro j _ hj
    rw [(stdOrthonormalBasis ℝ W).orthonormal.2 hj]; simp
  · simp

theorem norm_toColumns_sq (T : W →L[ℝ] W') :
    ‖toColumns W W' T‖ ^ 2 = ∑ i, ‖T (stdOrthonormalBasis ℝ W i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

theorem sum_inner_stdOrthonormalBasis_sq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (w : V) : ∑ i, ⟪stdOrthonormalBasis ℝ V i, w⟫ ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner w w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm w, sq]

theorem sum_norm_sq_apply_stdOrthonormalBasis_adjoint (T : W →L[ℝ] W') :
    ∑ i, ‖T (stdOrthonormalBasis ℝ W i)‖ ^ 2 =
      ∑ j, ‖ContinuousLinearMap.adjoint T (stdOrthonormalBasis ℝ W' j)‖ ^ 2 := by
  simp only [← sum_inner_stdOrthonormalBasis_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

theorem norm_toColumns_leftRightCompL (A : W' →L[ℝ] W') (B C : W →L[ℝ] W) (T : W →L[ℝ] W')
    (hA : ∀ v, ‖A v‖ = ‖v‖) (hC : ∀ v, ‖C v‖ = ‖v‖) (hCB : C * B = 1) :
    ‖toColumns W W' (leftRightCompL W W' A B T)‖ = ‖toColumns W W' T‖ := by
  have hin : ∀ u v, ⟪C u, C v⟫ = ⟪u, v⟫ := fun u v =>
    LinearIsometry.inner_map_map ⟨C.toLinearMap, hC⟩ u v
  have hadj : ∀ y z, ⟪y, B z⟫ = ⟪C y, z⟫ := fun y z => by
    rw [← hin]; congr 1
    show (C * B) z = z
    rw [hCB]; rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toColumns_sq, norm_toColumns_sq, sum_norm_sq_apply_stdOrthonormalBasis_adjoint T]
  simp only [leftRightCompL_apply, hA]
  simp only [← sum_inner_stdOrthonormalBasis_sq (T _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hC, ← sum_inner_stdOrthonormalBasis_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj, real_inner_comm]

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def homCocycle (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') : TransitionCocycle 𝒜 (HomColumns W W') := fun a b x =>
  (toColumns W W').comp ((leftRightCompL W W' (κ' a b x) (κ b a (𝒜.transition a b x))).comp (ofColumns W W'))

theorem homCocycle_apply (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (c : HomColumns W W') :
    homCocycle κ κ' a b x c = toColumns W W' (leftRightCompL W W' (κ' a b x) (κ b a (𝒜.transition a b x)) (ofColumns W W' c)) := rfl

theorem homCocycle_isOrthogonalCocycle (hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b)) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}
    (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) : (homCocycle κ κ').IsOrthogonalCocycle where
  contDiffOn a b := by
    have hB : ContDiffOn ℝ ∞ (fun x => κ b a (𝒜.transition a b x)) (𝒜.overlap a b) :=
      (hκ.contDiffOn b a).comp (hψ a b) (fun x hx => transition_mem_overlap_symm hx)
    have hconj : ContDiffOn ℝ ∞ (fun x => leftRightCompL W W' (κ' a b x) (κ b a (𝒜.transition a b x))) (𝒜.overlap a b) :=
      (contDiffOn_const.clm_apply hB).clm_comp (contDiffOn_const.clm_apply (hκ'.contDiffOn a b))
    exact contDiffOn_const.clm_comp (hconj.clm_comp contDiffOn_const)
  norm_apply_eq a b x hx c := by
    rw [homCocycle_apply, norm_toColumns_leftRightCompL _ _ _ _ (hκ'.norm_apply_eq a b x hx) (hκ.norm_apply_eq a b x hx) (mul_swap_transition_eq_one hκ hx).1, toColumns_ofColumns]
  apply_self_eq_one a x hx := by
    ext1 c
    rw [homCocycle_apply, transition_self_apply hx, hκ.apply_self_eq_one a x hx, hκ'.apply_self_eq_one a x hx]
    show toColumns W W' (leftRightCompL W W' 1 1 (ofColumns W W' c)) = c
    have : leftRightCompL W W' 1 1 (ofColumns W W' c) = ofColumns W W' c := by ext1 v; rfl
    rw [this, toColumns_ofColumns]
  mul_comp_eq a b c x hx := by
    obtain ⟨hab, hac⟩ := hx
    have hy1 : 𝒜.transition a c x ∈ 𝒜.overlap c b := transition_mem_overlap_of_mem hac hab
    have hy2 : 𝒜.transition a c x ∈ 𝒜.overlap c a := transition_mem_overlap_symm hac
    have e1 := hκ'.mul_comp_eq a b c x ⟨hab, hac⟩
    have e2 := hκ.mul_comp_eq c b a _ ⟨hy1, hy2⟩
    rw [transition_transition hac] at e2
    ext1 c0
    rw [ContinuousLinearMap.mul_apply, homCocycle_apply, homCocycle_apply, homCocycle_apply, ofColumns_toColumns, transition_transition hab]
    congr 1
    ext1 w
    simp only [leftRightCompL_apply]
    rw [← e1, ← e2]
    rfl

theorem ofColumns_homCocycle_apply {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) (c : HomColumns W W') (w : W) :
    ofColumns W W' (homCocycle κ κ' a b x c) (κ a b x w) = κ' a b x (ofColumns W W' c w) := by
  rw [homCocycle_apply, ofColumns_toColumns, leftRightCompL_apply]
  congr 2
  show (κ b a (𝒜.transition a b x) * κ a b x) w = w
  rw [(mul_swap_transition_eq_one hκ hx).2]; rfl

theorem toColumns_eq_homCocycle_of_comp_eq {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) (T S : W →L[ℝ] W') (h : T.comp (κ a b x) = (κ' a b x).comp S) :
    toColumns W W' T = homCocycle κ κ' a b x (toColumns W W' S) := by
  rw [homCocycle_apply, ofColumns_toColumns]
  congr 1
  ext1 w
  rw [leftRightCompL_apply]
  have := congrArg (fun L : W →L[ℝ] W' => L (κ b a (𝒜.transition a b x) w)) h
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [← this]
  congr 1
  show w = (κ a b x * κ b a (𝒜.transition a b x)) w
  rw [(mul_swap_transition_eq_one hκ hx).1]; rfl

end

end SuperpositionOperatorSmoothness
end MonopoleEquations
