import MonopoleEquations.ProductDecompositionDegree.SelfDualFieldStrengthMap
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.SplitFieldEquation
open MonopoleEquations

section
variable {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']

theorem orthogonalSumMap_toLp (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (a : W) (b : W₁) :
    orthogonalSumMap f g (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (f a, g b) := rfl
theorem orthogonalSumMap_fst (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (w : OrthogonalSum W W₁) :
    (orthogonalSumMap f g w).fst = f w.fst := rfl
theorem orthogonalSumMap_snd (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (w : OrthogonalSum W W₁) :
    (orthogonalSumMap f g w).snd = g w.snd := rfl
theorem toLp_add_toLp (a a' : W) (b b' : W₁) :
    (WithLp.toLp 2 (a, b) + WithLp.toLp 2 (a', b') : OrthogonalSum W W₁) = WithLp.toLp 2 (a + a', b + b') := rfl

theorem differentiableAt_of_contDiffOn_isOpen (f : RealFourSpace → W) {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem codiffSelfDualOperator_add (e : Frame) (Γ : Connection W) (f g : RealFourSpace → CotangentTensor W) (x : RealFourSpace) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : codiffSelfDualOperator e Γ (fun y => f y + g y) x = codiffSelfDualOperator e Γ f x + codiffSelfDualOperator e Γ g x := by
  simp only [codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong_add hf hg, map_add, Finset.sum_add_distrib]

theorem oneFormMap_id (w : CotangentTensor W) : oneFormMap (ContinuousLinearMap.id ℝ W) w = w :=
  piLp_ext fun i => cotangentTensorMap_one_apply _ w i
end

section
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem restrict_fieldEquation_eq_reducedEquation (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) (Q : QuaternionicRepresentation r s W) (σ : Fin s₁ → Fin s)
    (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (ρ' : V →L[ℝ] W)
    (hmu : ∀ a v w, P.polarizedMomentMap a v w = InfinitesimalGaugeAlgebra.extendByZero σ (P₁.polarizedMomentMap a (ρ v) (ρ w)) + Q.polarizedMomentMap a (ρ' v) (ρ' w))
    (hri : ∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = ξ)
    (hsc : ∀ c (ξ : InfinitesimalGaugeAlgebra r s), InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.couplingScale c ξ) = InfinitesimalGaugeAlgebra.couplingScale (c ∘ GaugeFactor.inclusion σ) (InfinitesimalGaugeAlgebra.restrict σ ξ))
    (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.restrict σ ξ) (InfinitesimalGaugeAlgebra.restrict σ η))
    (hq : ∀ a v, ρ (P.quaternionMul a v) = P₁.quaternionMul a (ρ v)) (hr : ∀ ξ v, ρ (P.infinitesimalAction ξ v) = P₁.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ ξ) (ρ v))
    (hρι : ∀ v, ρ (ι v) = v) (hρ'ι : ∀ v, ρ' (ι v) = 0)
    {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U)
    (e e₁ : Frame) (he : Set.EqOn e₁ e U)
    (At : GaugePotential r s) (A₁t : GaugePotential r s₁) (hAt : ∀ y ∈ U, A₁t y = oneFormMap (InfinitesimalGaugeAlgebra.restrict σ) (At y))
    (hsA : ContDiffOn ℝ ∞ At U)
    (u : RealFourSpace → ConfigurationFibre r s V) (u1 : RealFourSpace → ConfigurationFibre r s₁ V₁) (hu1 : ∀ y ∈ U, u1 y = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict σ)) ρ (u y))
    (hsu : ContDiffOn ℝ ∞ u U)
    (c : GaugeFactor r s → ℝ) (η : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (η₁ : SelfDualTensor (InfinitesimalGaugeAlgebra r s₁)) (hη : η = 0) (hη₁ : η₁ = 0) :
    orthogonalSumMap (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ)) ρ
      ((WithLp.toLp 2 (P.curvatureResidual c e (fun y => At y + (u y).fst) (fun y => (u y).snd) x - η,
          P.chiralOperator e (fun y => At y + (u y).fst) (fun y => (u y).snd) x) : EquationFibre r s V) +
        WithLp.toLp 2 (P.scaledMomentMap c (u x).snd (u x).snd - P.scaledMomentMap c ((ι ∘L ρ) (u x).snd) (u x).snd, 0)) =
    WithLp.toLp 2 (P₁.curvatureResidual (c ∘ GaugeFactor.inclusion σ) e₁ (fun y => A₁t y + (u1 y).fst) (fun y => (u1 y).snd) x - η₁,
      P₁.chiralOperator e₁ (fun y => A₁t y + (u1 y).fst) (fun y => (u1 y).snd) x) := by
  have hnx : U ∈ 𝓝 x := hU.mem_nhds hx
  have hsf : ContDiffOn ℝ ∞ (fun y => (u y).fst) U :=
    (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn hsu
  have hss : ContDiffOn ℝ ∞ (fun y => (u y).snd) U :=
    (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn hsu
  have hdA : DifferentiableAt ℝ (fun y => At y + (u y).fst) x := differentiableAt_of_contDiffOn_isOpen _ hU hx (hsA.add hsf)
  have hdΦ : DifferentiableAt ℝ (fun y => (u y).snd) x := differentiableAt_of_contDiffOn_isOpen _ hU hx hss
  have he' : e₁ =ᶠ[𝓝 x] e := Filter.eventually_of_mem hnx he
  have hA' : (fun y => A₁t y + (u1 y).fst) =ᶠ[𝓝 x] fun y => oneFormMap (InfinitesimalGaugeAlgebra.restrict σ) (At y + (u y).fst) :=
    Filter.eventually_of_mem hnx fun y hy => by beta_reduce; rw [hAt y hy, hu1 y hy, orthogonalSumMap_fst, map_add]
  have hΦ' : (fun y => (u1 y).snd) =ᶠ[𝓝 x] fun y => ρ (u y).snd :=
    Filter.eventually_of_mem hnx fun y hy => by beta_reduce; rw [hu1 y hy, orthogonalSumMap_snd]
  have k1 : selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (P.curvatureResidual c e (fun y => At y + (u y).fst) (fun y => (u y).snd) x - η +
      (P.scaledMomentMap c (u x).snd (u x).snd - P.scaledMomentMap c ((ι ∘L ρ) (u x).snd) (u x).snd)) =
      P₁.curvatureResidual (c ∘ GaugeFactor.inclusion σ) e₁ (fun y => A₁t y + (u1 y).fst) (fun y => (u1 y).snd) x - η₁ := by
    rw [hη, hη₁, sub_zero, sub_zero]
    simp only [QuaternionicRepresentation.curvatureResidual, ContinuousLinearMap.comp_apply, sub_add_sub_cancel, map_sub]
    rw [← selfDualFieldStrength_oneFormMap _ hbr e _ x hdA, restrict_scaledMomentMap_eq_reduced P P₁ Q σ ι ρ ρ' hmu hri hsc hρι hρ'ι, selfDualFieldStrength_congr he' hA',
      hΦ'.eq_of_nhds]
  have k2 : ρ (P.chiralOperator e (fun y => At y + (u y).fst) (fun y => (u y).snd) x + 0) =
      P₁.chiralOperator e₁ (fun y => A₁t y + (u1 y).fst) (fun y => (u1 y).snd) x := by
    rw [add_zero, map_chiralOperator P P₁ (InfinitesimalGaugeAlgebra.restrict σ) ρ hq hr e _ _ x hdΦ]
    exact chiralOperator_congr P₁ he'.symm hA'.symm.eq_of_nhds hΦ'.symm
  rw [toLp_add_toLp, orthogonalSumMap_toLp, k1, k2]

end
section
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem orthogonalSum_toLp_fst {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] (a : A) (b : B) : (WithLp.toLp 2 (a, b) : OrthogonalSum A B).fst = a := rfl
theorem orthogonalSum_toLp_snd {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] (a : A) (b : B) : (WithLp.toLp 2 (a, b) : OrthogonalSum A B).snd = b := rfl
theorem orthogonalSum_add_snd {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] (p q : OrthogonalSum A B) : (p + q).snd = p.snd + q.snd := rfl

theorem circleFactorCoord_fieldEquation_eq_codiffSelfDual (hDD : CodiffSelfDualIdentities) (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) (Q : QuaternionicRepresentation r s W)
    (σ : Fin s₁ → Fin s) (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁) (ρ' : V →L[ℝ] W) (b₀ : Fin s)
    (hmu : ∀ a v w, P.polarizedMomentMap a v w = InfinitesimalGaugeAlgebra.extendByZero σ (P₁.polarizedMomentMap a (ρ v) (ρ w)) + Q.polarizedMomentMap a (ρ' v) (ρ' w))
    (hci : ∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.extendByZero σ ξ) = 0) (hρ'ι : ∀ v, ρ' (ι v) = 0)
    (hbc : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.bracket ξ η) = 0)
    {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) (e : Frame) (At : GaugePotential r s)
    (hsA : ContDiffOn ℝ ∞ At U) (hA0 : ∀ m, selfDualFieldStrength e At x m (.inr b₀) = 0)
    (u : RealFourSpace → ConfigurationFibre r s V) (hsu : ContDiffOn ℝ ∞ u U) (ub : RealFourSpace → CotangentTensor ℝ)
    (hub : ∀ y ∈ U, ub y = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (u y).fst)
    (c : GaugeFactor r s → ℝ) (η : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (hη : η = 0) :
    selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) ((WithLp.toLp 2 (P.curvatureResidual c e (fun y => At y + (u y).fst) (fun y => (u y).snd) x - η,
          P.chiralOperator e (fun y => At y + (u y).fst) (fun y => (u y).snd) x) : EquationFibre r s V) +
        WithLp.toLp 2 (P.scaledMomentMap c (u x).snd (u x).snd - P.scaledMomentMap c ((ι ∘L ρ) (u x).snd) (u x).snd, 0)).fst =
    (codiffSelfDualOperator e (0 : Connection ℝ) ub x).snd := by
  have hnx : U ∈ 𝓝 x := hU.mem_nhds hx
  have hsf : ContDiffOn ℝ ∞ (fun y => (u y).fst) U := (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn hsu
  have hdAt : DifferentiableAt ℝ At x := differentiableAt_of_contDiffOn_isOpen _ hU hx hsA
  have hdf : DifferentiableAt ℝ (fun y => (u y).fst) x := differentiableAt_of_contDiffOn_isOpen _ hU hx hsf
  have hdA : DifferentiableAt ℝ (fun y => At y + (u y).fst) x := hdAt.add hdf
  rw [toLp_add_toLp, orthogonalSum_toLp_fst, hη, sub_zero]
  simp only [QuaternionicRepresentation.curvatureResidual, ContinuousLinearMap.comp_apply, sub_add_sub_cancel, map_sub,
    circleFactorCoord_scaledMomentMap_eq_zero P P₁ Q σ ι ρ ρ' b₀ hmu hci hρ'ι, sub_zero]
  rw [selfDualFieldStrength_map_eq_codiffSelfDual_snd hDD _ hbc e _ x hdA]
  have hsplit : (fun y => oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (At y + (u y).fst)) =
      fun y => oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (At y) + oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (u y).fst := funext fun y => map_add _ _ _
  have h0 : (codiffSelfDualOperator e (0 : Connection ℝ) (fun y => oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (At y)) x).snd = 0 := by
    rw [← selfDualFieldStrength_map_eq_codiffSelfDual_snd hDD _ hbc e At x hdAt]
    exact piLp_ext fun m => by rw [selfDualTensorMap_one_apply]; exact hA0 m
  have hub' : ub =ᶠ[𝓝 x] fun y => oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (u y).fst := Filter.eventually_of_mem hnx hub
  rw [hsplit, codiffSelfDualOperator_add e (0 : Connection ℝ) (fun y => oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (At y)) (fun y => oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (u y).fst) x ((oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀)).differentiableAt.comp x hdAt)
    ((oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀)).differentiableAt.comp x hdf), orthogonalSum_add_snd, h0, zero_add]
  exact congrArg WithLp.snd (firstOrderOperator_congr hub' (codiffSelfDualSymbol ℝ)).eq_of_nhds.symm

theorem passiveMap_fieldEquation_snd_eq (P : QuaternionicRepresentation r s V) (Q : QuaternionicRepresentation r s W) (ρ' : V →L[ℝ] W)
    (hq : ∀ a v, ρ' (P.quaternionMul a v) = Q.quaternionMul a (ρ' v)) (hr : ∀ ξ v, ρ' (P.infinitesimalAction ξ v) = Q.infinitesimalAction ξ (ρ' v))
    {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) (e : Frame) (At : GaugePotential r s)
    (u : RealFourSpace → ConfigurationFibre r s V) (hsu : ContDiffOn ℝ ∞ u U) (us : RealFourSpace → W) (hus : ∀ y ∈ U, us y = ρ' (u y).snd)
    (a' : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (ha' : a' = (u x).fst) (Y1 Y2 : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :
    ρ' ((WithLp.toLp 2 (Y1, P.chiralOperator e (fun y => At y + (u y).fst) (fun y => (u y).snd) x) : EquationFibre r s V) +
        WithLp.toLp 2 (Y2, 0)).snd = Q.chiralOperator e At us x + ∑ i, Q.symbol i (Q.infinitesimalAction (a' i) (us x)) := by
  have hnx : U ∈ 𝓝 x := hU.mem_nhds hx
  have hss : ContDiffOn ℝ ∞ (fun y => (u y).snd) U := (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp_contDiffOn hsu
  have hdΦ : DifferentiableAt ℝ (fun y => (u y).snd) x := differentiableAt_of_contDiffOn_isOpen _ hU hx hss
  have hus' : us =ᶠ[𝓝 x] fun y => ρ' (u y).snd := Filter.eventually_of_mem hnx hus
  rw [toLp_add_toLp, orthogonalSum_toLp_snd, add_zero,
    map_chiralOperator P Q (ContinuousLinearMap.id ℝ _) ρ' hq (fun ξ v => by rw [ContinuousLinearMap.id_apply]; exact hr ξ v)
      e _ _ x hdΦ]
  simp only [oneFormMap_id]
  rw [chiralOperator_add_potential Q e At (fun y => (u y).fst), chiralOperator_congr Q (Filter.EventuallyEq.refl _ e) rfl hus'.symm,
    hus x hx, ha']

theorem oneForm_ext_of_restrict_circleFactorCoord (σ : Fin s₁ → Fin s) (b₀ : Fin s)
    (hdec : ∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.extendByZero σ (InfinitesimalGaugeAlgebra.restrict σ ξ) + InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) = ξ)
    (w w' : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (h1 : oneFormMap (InfinitesimalGaugeAlgebra.restrict σ) w = oneFormMap (InfinitesimalGaugeAlgebra.restrict σ) w')
    (h2 : oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) w = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) w') : w = w' :=
  piLp_ext fun i => by
    have e1 := congrArg (fun z => z i) h1
    have e2 := congrArg (fun z => z i) h2
    simp only [oneFormMap, cotangentTensorMap_one_apply] at e1 e2
    rw [← hdec (w i), ← hdec (w' i), e1, e2]
end

end MonopoleEquations.SplitFieldEquation
