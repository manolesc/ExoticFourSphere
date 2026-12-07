import MonopoleEquations.ConnectionsAndCurvature.ClosedTwoFormPrimitive
import MonopoleEquations.ConnectionsAndCurvature.TwoFormFrameComponents
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace RadialHomotopyIntegral
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {e : Frame} {U : Set RealFourSpace} {z : RealFourSpace}

theorem exists_covariantDeriv_eq_of_antisymmetrize_eq_zero {a : RealFourSpace → CotangentTensor W} (he : e.IsSmoothOn U) (hz : StarConvex ℝ z U)
    (ha : ContDiffOn ℝ ∞ a U) (hcl : ∀ x ∈ U, antisymmetrize W (covariantDeriv e (Connection.cotangentTensor 0 e) a x) = 0) :
    ∃ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, covariantDeriv e 0 f x = a x := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  set α : RealFourSpace → RealFourSpace →L[ℝ] W := fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ RealFourSpace W
    (EuclideanSpace.proj i ∘L e.coframe y) (a y i) with hαdef
  have hα : ContDiffOn ℝ ∞ α U := ContDiffOn.sum fun i _ =>
    (contDiffOn_const.clm_apply (contDiffOn_const.clm_comp he.contDiffOn_coframe)).clm_apply
      ((contDiffOn_piLp_iff.mp ha) i)
  have hαa : ∀ y ∈ U, ∀ j, α y (e.basisVector j y) = a y j := by
    intro y hy j
    simp [α, Frame.basisVector, he.coframe_apply_frame hy]
  have hfa : ∀ y ∈ U, frameComponents e α y = a y := fun y hy => by
    ext j; simp [hαa y hy]
  have hsym : ∀ x ∈ U, ∀ v w, fderiv ℝ α x v w = fderiv ℝ α x w v := by
    intro x hx
    have hcov : covariantDeriv e (Connection.cotangentTensor 0 e) a x = covariantDeriv e (Connection.cotangentTensor 0 e) (frameComponents e α) x :=
      (covariantDeriv_congr (Filter.eventually_of_mem (he.isOpen.mem_nhds hx)
        fun y hy => (hfa y hy).symm)).eq_of_nhds
    have hb : ∀ i j, fderiv ℝ α x (e.basisVector i x) (e.basisVector j x) -
        fderiv ℝ α x (e.basisVector j x) (e.basisVector i x) = 0 := by
      intro i j
      rw [← antisymmetrize_covariantDeriv_frameComponents he hα hx, ← hcov, hcl x hx]; rfl
    have h1 : ∀ u j, fderiv ℝ α x u (e.basisVector j x) - fderiv ℝ α x (e.basisVector j x) u = 0 := by
      intro u j
      have := apply_eq_zero_of_basisVector he hx (M := (ContinuousLinearMap.apply ℝ W (e.basisVector j x)) ∘L
        fderiv ℝ α x - fderiv ℝ α x (e.basisVector j x)) (fun i => by simpa using hb i j) u
      simpa using this
    intro v w
    have := apply_eq_zero_of_basisVector he hx (M := fderiv ℝ α x v - (ContinuousLinearMap.apply ℝ W v) ∘L
      fderiv ℝ α x) (fun j => by simpa using h1 v j) w
    simpa [sub_eq_zero] using this
  obtain ⟨f, hf, hfd⟩ := exists_primitive_of_fderiv_symm he.isOpen hz hα hsym
  refine ⟨f, hf, fun x hx => ?_⟩
  ext i
  simp [covariantDerivAlong, Frame.directionalDeriv, (hfd x hx).fderiv, hαa x hx]

theorem exists_antisymmetrize_covariantDeriv_eq_of_cyclic_sum {B : RealFourSpace → CotangentTensor (CotangentTensor W)} (he : e.IsSmoothOn U) (hz : StarConvex ℝ z U)
    (hB : ContDiffOn ℝ ∞ B U) (hsk : ∀ x ∈ U, ∀ i j, B x j i = -B x i j)
    (hcl : ∀ x ∈ U, ∀ i j k, covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) B x i j k +
      covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) B x j k i + covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) B x k i j = 0) :
    ∃ a : RealFourSpace → CotangentTensor W, ContDiffOn ℝ ∞ a U ∧ ∀ x ∈ U, antisymmetrize W (covariantDeriv e (Connection.cotangentTensor 0 e) a x) = B x := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  set β : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W := fun y => ∑ i, ∑ j,
    ContinuousLinearMap.smulRightL ℝ RealFourSpace (RealFourSpace →L[ℝ] W) (EuclideanSpace.proj i ∘L e.coframe y)
      (ContinuousLinearMap.smulRightL ℝ RealFourSpace W (EuclideanSpace.proj j ∘L e.coframe y) (B y i j))
    with hβdef
  have hβ : ContDiffOn ℝ ∞ β U := ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (contDiffOn_const.clm_apply (contDiffOn_const.clm_comp he.contDiffOn_coframe)).clm_apply
      ((contDiffOn_const.clm_apply (contDiffOn_const.clm_comp he.contDiffOn_coframe)).clm_apply
        ((contDiffOn_piLp_iff.mp ((contDiffOn_piLp_iff.mp hB) i)) j))
  have hβB : ∀ y ∈ U, ∀ i j, β y (e.basisVector i y) (e.basisVector j y) = B y i j := by
    intro y hy i j
    simp [β, Frame.basisVector, he.coframe_apply_frame hy]
  have hfr : ∀ y ∈ U, twoFormFrameComponents e β y = B y := fun y hy => by
    ext i j; simp [hβB y hy]
  have hskew : ∀ x ∈ U, ∀ v w, β x v w = -β x w v := by
    intro x hx
    have h0 : ∀ i j, β x (e.basisVector i x) (e.basisVector j x) + β x (e.basisVector j x) (e.basisVector i x) = 0 := by
      intro i j; rw [hβB x hx, hβB x hx, hsk x hx]; abel
    have h1 : ∀ v j, β x v (e.basisVector j x) + β x (e.basisVector j x) v = 0 := by
      intro v j
      have := apply_eq_zero_of_basisVector he hx (M := (ContinuousLinearMap.apply ℝ W (e.basisVector j x)) ∘L β x +
        β x (e.basisVector j x)) (fun i => by simpa using h0 i j) v
      simpa using this
    intro v w
    have := apply_eq_zero_of_basisVector he hx (M := (ContinuousLinearMap.apply ℝ W w) ∘L β x + β x w)
      (fun i => by simpa [add_comm] using h1 w i) v
    simp at this
    exact eq_neg_of_add_eq_zero_left this
  have hclo : ∀ x ∈ U, ∀ u v w, fderiv ℝ β x u v w + fderiv ℝ β x v w u +
      fderiv ℝ β x w u v = 0 := by
    intro x hx
    set L := fderiv ℝ β x with hL
    have hcov : covariantDeriv e ((Connection.cotangentTensor (0 : Connection W) e).cotangentTensor e) B x =
        covariantDeriv e ((Connection.cotangentTensor (0 : Connection W) e).cotangentTensor e) (twoFormFrameComponents e β) x :=
      (covariantDeriv_congr (Filter.eventually_of_mem (he.isOpen.mem_nhds hx)
        fun y hy => (hfr y hy).symm)).eq_of_nhds
    have hbas : ∀ i j k, L (e.basisVector i x) (e.basisVector j x) (e.basisVector k x) + L (e.basisVector j x) (e.basisVector k x) (e.basisVector i x) +
        L (e.basisVector k x) (e.basisVector i x) (e.basisVector j x) = 0 := by
      intro i j k
      rw [hL, ← cyclic_sum_covariantDeriv_twoFormFrameComponents he hβ hx (hskew x hx), ← hcov]; exact hcl x hx i j k
    have hZ : ∀ b c : RealFourSpace, (∀ i, L (e.basisVector i x) b c + L b c (e.basisVector i x) + L c (e.basisVector i x) b = 0) →
        ∀ u, L u b c + L b c u + L c u b = 0 := by
      intro b c h u
      have := apply_eq_zero_of_basisVector he hx (M := (ContinuousLinearMap.apply ℝ W c ∘L
        ContinuousLinearMap.apply ℝ (RealFourSpace →L[ℝ] W) b) ∘L L + L b c +
        ContinuousLinearMap.apply ℝ W b ∘L L c) (fun i => by simpa using h i) u
      simpa using this
    have hA : ∀ u j k, L u (e.basisVector j x) (e.basisVector k x) + L (e.basisVector j x) (e.basisVector k x) u +
        L (e.basisVector k x) u (e.basisVector j x) = 0 := fun u j k => hZ _ _ (fun i => hbas i j k) u
    have hB' : ∀ u v k, L v (e.basisVector k x) u + L (e.basisVector k x) u v + L u v (e.basisVector k x) = 0 :=
      fun u v k => hZ _ _ (fun j => by linear_combination (norm := module) hA u j k) v
    intro u v w
    have := hZ u v (fun k => by linear_combination (norm := module) hB' u v k) w
    linear_combination (norm := module) this
  obtain ⟨α, hα, hdα⟩ := exists_oneForm_primitive_of_closed_twoForm he.isOpen hz hβ hskew hclo
  refine ⟨frameComponents e α, contDiffOn_frameComponents he hα, fun x hx => ?_⟩
  ext i j
  rw [antisymmetrize_covariantDeriv_frameComponents he hα hx, hdα x hx, hβB x hx]

end RadialHomotopyIntegral
end MonopoleEquations
