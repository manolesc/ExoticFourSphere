import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrthogonalCocycleSumEndomorphism
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalTransitionCocycles
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

def quaternionStarL : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c p => by ext <;> simp }

theorem quaternionCoords_eq_inner (p : ℍ) (m : Fin 4) : quaternionCoords p m = ⟪quaternionBasis m, p⟫ := by
  fin_cases m <;> simp [quaternionCoords, quaternionBasis, Quaternion.inner_def]

theorem contDiffOn_frameChange {U : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k U) :
    ContDiffOn ℝ ∞ (SpinGaugeMonoid.frameChange k) U := by
  have h1 : ContDiffOn ℝ ∞ (fun x => star (k x).1) U :=
    quaternionStarL.contDiff.comp_contDiffOn (contDiff_fst.comp_contDiffOn hk)
  have h2 : ContDiffOn ℝ ∞ (fun x => star (star (k x).2.1)) U :=
    quaternionStarL.contDiff.comp_contDiffOn (quaternionStarL.contDiff.comp_contDiffOn
      (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hk)))
  show ContDiffOn ℝ ∞ (fun x => leftRightMulCLM (star (k x).1) (star (k x).2.1)) U
  unfold leftRightMulCLM
  apply contDiffOn_piLpCLM
  intro m
  refine ContDiffOn.sum fun n _ => ?_
  have hc : ContDiffOn ℝ ∞ (fun x => leftRightMulMatrix (star (k x).1) (star (k x).2.1) m n) U := by
    simp only [leftRightMulMatrix, quaternionCoords_eq_inner]
    exact contDiffOn_const.inner ℝ ((h1.mul contDiffOn_const).mul h2)
  exact hc.smul (contDiffOn_const (c := piLpProj ℝ n))

theorem cotangentTensorMap_one_one : pullbackTensorMap (1 : RealFourSpace →L[ℝ] RealFourSpace) (1 : W →L[ℝ] W) = 1 := by
  ext1 w; refine PiLp.ext fun i => ?_
  rw [cotangentTensorMap_one_apply]; rfl

theorem contDiffOn_cotangentTensorMap {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {U : Set RealFourSpace}
    {O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace} {κ : RealFourSpace → W →L[ℝ] W'}
    (hO : ContDiffOn ℝ ∞ O U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun x => pullbackTensorMap (O x) (κ x)) U := by
  unfold pullbackTensorMap
  apply contDiffOn_piLpCLM
  intro i
  refine ContDiffOn.sum fun j _ => ?_
  exact ContDiffOn.smul ((contDiffOn_piLp_iff.mp (hO.clm_apply contDiffOn_const)) j)
    (hκ.clm_comp contDiffOn_const)

theorem norm_star_quaternion (p : ℍ) : ‖star p‖ = ‖p‖ := norm_star p

theorem isOrthogonalCocycle_cotangentTensorCocycle (hI : LocalIsometryNaturality) (hT : LeftRightMulIsDoubleCover) (hC : TransitionGroupoidLaws) (hE : FieldEquationTransitionCovariance)
    (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜)
    (hks : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ z, P.IsIneffectiveCentral z ∧ ∀ᶠ y in 𝓝 x, B.liftedTransition a a y = z)
    {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) : (B.cotangentTensorCocycle κ).IsOrthogonalCocycle where
  contDiffOn a b := contDiffOn_cotangentTensorMap (contDiffOn_frameChange (B.contDiffOn_liftedTransition a b)) (hκ.contDiffOn a b)
  norm_apply_eq a b x hx v := by
    have hn := hE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)
    have hO : ∀ v, ‖SpinGaugeMonoid.frameChange (B.liftedTransition a b) x v‖ = ‖v‖ :=
      (hT.2.2.1 _ _ (by rw [norm_star_quaternion]; exact hn.2.2.2.1) (by rw [norm_star_quaternion]; exact hn.2.2.2.2.1)).1
    exact (hI.norm_cotangentTensorMap hO (hκ.norm_apply_eq a b x hx)).1 v
  apply_self_eq_one a x hx := by
    obtain ⟨z, hz, hev⟩ := hks a x hx
    have hO := (hC.transition_eq_of_isIneffectiveCentral (e := Frame.flat) (ψ := id) (ψ' := id) (k := fun _ => (1 : SpinGaugeMonoid r s))
      (k' := B.liftedTransition a a) (x := x) hP hz (hev.mono fun y hy => by rw [hy, mul_one]) rfl).2.2.2.1
    show pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a a) x) (κ a a x) = 1
    rw [hO, hκ.apply_self_eq_one a x hx]
    show pullbackTensorMap (leftRightMulCLM (star (1 : SpinGaugeMonoid r s).1) (star (1 : SpinGaugeMonoid r s).2.1)) 1 = 1
    simp only [Prod.fst_one, Prod.snd_one, star_one, hT.2.1]
    exact cotangentTensorMap_one_one
  mul_comp_eq a b c x hx := by
    obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
    have hO := (hC.transition_eq_of_isIneffectiveCentral (e := Frame.flat) (ψ := id) (ψ' := id) (k := B.liftedTransition a c)
      (k' := fun y => B.liftedTransition a b y * B.liftedTransition b c (𝒜.transition a b y)) (x := x) hP hz hev rfl).2.2.2.1
    have h2 := hκ.mul_comp_eq a b c x hx
    rw [ContinuousLinearMap.mul_def] at h2
    rw [ContinuousLinearMap.mul_def]
    show pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (κ a b x) ∘L
      pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition b c) (𝒜.transition a b x)) (κ b c (𝒜.transition a b x)) =
        pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a c) x) (κ a c x)
    rw [(hI.cotangentTensorMap_comp _ _ _ _).1, h2, ← hO]
    congr 1
    show leftRightMulCLM (star (B.liftedTransition b c (𝒜.transition a b x)).1) (star (B.liftedTransition b c (𝒜.transition a b x)).2.1) ∘L
      leftRightMulCLM (star (B.liftedTransition a b x).1) (star (B.liftedTransition a b x).2.1) =
        leftRightMulCLM (star (B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)).1)
          (star (B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x)).2.1)
    rw [Prod.fst_mul, Prod.snd_mul, Prod.fst_mul, star_mul, star_mul, hT.1]
    rfl

end OrthogonalTransitionCocycles
end MonopoleEquations
