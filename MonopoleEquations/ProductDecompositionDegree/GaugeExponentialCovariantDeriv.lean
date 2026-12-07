import MonopoleEquations.ProductDecompositionDegree.GaugeExponentialCircleFactor
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeExponential

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

set_option maxHeartbeats 1600000 in
theorem circleComponent_action_exp_eq_neg_covariantDeriv (Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s) (hLg : ∀ w, Lg w = w.gaugePart)
    (hmk : ∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g)
    (hG : 𝒟.IsGeometric 𝒮) (b₀ : Fin s) (t : ℝ) (u : B.adjointCocycle.smoothSections) (w : B.fibreAlgebraCocycle.smoothSections)
    (hw : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (u.1 a x))))
    (f : 𝒜.LocalFamily ℝ) (hf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (u.1 a x)) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) :
    oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) ((𝒮.gaugeAction t w 0).1 a x).fst = -covariantDeriv ((𝒟.metric t).frame a) (0 : Connection ℝ) (f a) x := by
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  have hnx : 𝒜.chartTarget a ∈ 𝓝 x := hU.mem_nhds hx
  have hus := (show B.adjointCocycle.IsSmoothSection u.1 ∧ _ from u.2).1.1 a
  have hws := (show B.fibreAlgebraCocycle.IsSmoothSection w.1 ∧ _ from w.2).1.1 a
  have hwd : DifferentiableAt ℝ (w.1 a) x :=
    ((hws.differentiableOn (by simp)) x hx).differentiableAt hnx
  set ψ : RealFourSpace → ℝ := fun y => InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (u.1 a y) with hψdef
  have hψd : DifferentiableAt ℝ ψ x :=
    ((((InfinitesimalGaugeAlgebra.circleFactorCoord b₀).contDiff.comp_contDiffOn hus).differentiableOn (by simp)) x hx).differentiableAt hnx
  have hz : 𝒮.gaugeAction t w 0 = 𝒮.derivCoupling (𝒮.covDeriv t w) w := by simp [ScaledGaugeSystem.gaugeAction]
  have htg : ∀ g : GaugeAmbientAlgebra r s, (P.gaugeToFibreAlgebra g).gaugePart = g := fun g => hmk _ _ _ _
  let Cb : GaugeAmbientAlgebra r s →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) b₀).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℍ) (Fin s → ℂ))
  have hCb : ∀ g, Cb g = g.2 b₀ := fun g => rfl
  have hval : ∀ y ∈ 𝒜.chartTarget a, Cb (Lg (w.1 a y)) = Complex.exp (ψ y • Complex.I) := by
    intro y hy
    rw [hw a y hy, hLg, htg, hCb, exp_snd_apply, exp_toGaugeAlgebra_snd_eq_cexp]
  have hg : (w.1 a x).gaugePart.2 b₀ = Complex.exp (ψ x • Complex.I) := by
    rw [← hCb, ← hLg]; exact hval x hx
  have hcomp : HasFDerivAt (fun y => Cb (Lg (w.1 a y))) ((Cb.comp Lg).comp (fderiv ℝ (w.1 a) x)) x :=
    (Cb.comp Lg).hasFDerivAt.comp x hwd.hasFDerivAt
  have heq : (fun y => Complex.exp (ψ y • Complex.I)) =ᶠ[𝓝 x] fun y => Cb (Lg (w.1 a y)) :=
    Filter.eventually_of_mem hnx fun y hy => (hval y hy).symm
  have hφ := hcomp.congr_of_eventuallyEq heq
  have hfeq : f a =ᶠ[𝓝 x] ψ := Filter.eventually_of_mem hnx fun y hy => hf a y hy
  have hA : ∀ i, (((𝒟.metric t).frame a).directionalDeriv i (w.1 a) x).gaugePart.2 b₀ =
      Complex.exp (ψ x • Complex.I) * (fderiv ℝ ψ x (((𝒟.metric t).frame a).basisVector i x) • Complex.I) := by
    intro i
    rw [← fderiv_cexp_smul_I ψ x _ hψd, hφ.fderiv, ← hCb, ← hLg]
    rfl
  have hE : Complex.exp (ψ x • Complex.I) * (starRingEnd ℂ) (Complex.exp (ψ x • Complex.I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.real_smul, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [hz, hG.derivCoupling_apply _ _ a x hx]
  ext i
  rw [oneFormMap, tenMap_one_apply]
  show InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (-InfinitesimalGaugeAlgebra.ofGaugeAlgebra (((𝒮.covDeriv t w).1 a x i).gaugePart * star (w.1 a x).gaugePart)) = _
  rw [hG.covDeriv_apply t w a x hx, covariantDeriv_g_eq_add_commutator P Lg hLg hmk]
  have hco : ∀ Z : GaugeAmbientAlgebra r s, InfinitesimalGaugeAlgebra.circleFactorCoord b₀ (InfinitesimalGaugeAlgebra.ofGaugeAlgebra Z) = (Z.2 b₀).im := fun Z => rfl
  rw [map_neg, hco]
  show _ = -(Frame.directionalDeriv ((𝒟.metric t).frame a) i (f a) x + (0 : Connection ℝ) x i (f a x))
  have hR : Frame.directionalDeriv ((𝒟.metric t).frame a) i (f a) x = fderiv ℝ ψ x (((𝒟.metric t).frame a).basisVector i x) := by
    unfold Frame.directionalDeriv; rw [hfeq.fderiv_eq]
  rw [hR]
  simp only [Prod.snd_mul, Prod.snd_add, Prod.snd_sub, Prod.snd_star, Pi.mul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.star_apply]
  rw [hA i, hg]
  have key : ∀ (E j : ℂ) (d : ℝ), E * (starRingEnd ℂ) E = 1 →
      (E * (d • Complex.I) + (j * E - E * j)) * star E = (d : ℂ) * Complex.I := by
    intro E j d h
    rw [Complex.star_def, Complex.real_smul]
    linear_combination ((d : ℂ) * Complex.I) * h
  rw [key _ _ _ hE]
  simp

end
end GaugeExponential
end MonopoleEquations
