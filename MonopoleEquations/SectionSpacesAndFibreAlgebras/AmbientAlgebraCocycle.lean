import MonopoleEquations.SectionSpacesAndFibreAlgebras.CotangentTensorCocycle
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalTransitionCocycles
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem norm_equivGaugeAmbientAlgebra_symm_sq (ζ : GaugeAmbientAlgebra r s) :
    ‖(GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm ζ‖ ^ 2 = ∑ i, ‖ζ.1 i‖ ^ 2 + ∑ j, ‖ζ.2 j‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

theorem norm_components_eq_one_of_mem_unitary {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) :
    (∀ i, ‖u.1 i‖ = 1) ∧ ∀ j, ‖u.2 j‖ = 1 := by
  have h := Unitary.star_mul_self_of_mem hu
  constructor
  · intro i
    have h1 : star (u.1 i) * u.1 i = 1 := congrArg (fun g : GaugeAmbientAlgebra r s => g.1 i) h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_star, norm_one] at h2
    nlinarith [norm_nonneg (u.1 i)]
  · intro j
    have h1 : star (u.2 j) * u.2 j = 1 := congrArg (fun g : GaugeAmbientAlgebra r s => g.2 j) h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_star, norm_one] at h2
    nlinarith [norm_nonneg (u.2 j)]

theorem norm_symm_unitary_conj {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (ζ : GaugeAmbientAlgebra r s) :
    ‖(GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm (u * ζ * star u)‖ = ‖(GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm ζ‖ := by
  obtain ⟨h1, h2⟩ := norm_components_eq_one_of_mem_unitary hu
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_equivGaugeAmbientAlgebra_symm_sq, norm_equivGaugeAmbientAlgebra_symm_sq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    show ‖u.1 i * ζ.1 i * star (u.1 i)‖ ^ 2 = _
    rw [norm_mul, norm_mul, norm_star, h1 i]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    show ‖u.2 j * ζ.2 j * star (u.2 j)‖ ^ 2 = _
    rw [norm_mul, norm_mul, norm_star, h2 j]; ring

theorem mul_mul_star_eq_of_isIneffectiveCentral {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) (ζ : GaugeAmbientAlgebra r s) :
    z.2.2 * ζ * star z.2.2 = ζ := by
  have hc : z.2.2 * ζ = ζ * z.2.2 :=
    congrArg (fun t : SpinGaugeMonoid r s => t.2.2) (hz.2.1 ((1 : ℍ), (1 : ℍ), ζ))
  have hu : z.2.2 * star z.2.2 = 1 :=
    congrArg (fun t : SpinGaugeMonoid r s => t.2.2) (Unitary.mul_star_self_of_mem hz.1)
  rw [hc, mul_assoc, hu, mul_one]

theorem ambientAlgebraCocycle_apply (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (y : GaugeAmbientAlgebraL2 r s) :
    B.ambientAlgebraCocycle a b x y = (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm
      (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s y * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) := by
  simp [LiftedPrincipalBundle.ambientAlgebraCocycle, ContinuousLinearMap.mulLeftRight_apply]

def starContinuousLinearMap : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c g => by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show star (c • g.1 i) = c • star (g.1 i)
        ext <;> simp
      · show star (c • g.2 j) = c • star (g.2 j)
        apply Complex.ext <;> simp }

theorem contDiff_star : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra r s → GaugeAmbientAlgebra r s) :=
  (starContinuousLinearMap : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff

theorem isOrthogonalCocycle_ambientAlgebraCocycle (hE : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary) (B : LiftedPrincipalBundle P 𝒜)
    (hks : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ z, P.IsIneffectiveCentral z ∧ ∀ᶠ y in 𝓝 x, B.liftedTransition a a y = z) : B.ambientAlgebraCocycle.IsOrthogonalCocycle where
  contDiffOn a b := by
    have hg : ContDiffOn ℝ ∞ (fun x => SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (𝒜.overlap a b) :=
      contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn (B.contDiffOn_liftedTransition a b))
    have h3 : ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s)
        (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x))) (𝒜.overlap a b) :=
      (contDiffOn_const.clm_apply hg).clm_apply (contDiff_star.comp_contDiffOn hg)
    exact contDiffOn_const.clm_comp (h3.clm_comp contDiffOn_const)
  norm_apply_eq a b x hx y := by
    rw [ambientAlgebraCocycle_apply, norm_symm_unitary_conj (u := SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (hE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)).2.2.2.2.2.1,
      ContinuousLinearEquiv.symm_apply_apply]
  apply_self_eq_one a x hx := by
    obtain ⟨z, hz, hev⟩ := hks a x hx
    ext1 y
    rw [ambientAlgebraCocycle_apply]
    show _ = y
    rw [show SpinGaugeMonoid.gaugePart (B.liftedTransition a a) x = z.2.2 by simp [SpinGaugeMonoid.gaugePart, hev.self_of_nhds], mul_mul_star_eq_of_isIneffectiveCentral hz,
      ContinuousLinearEquiv.symm_apply_apply]
  mul_comp_eq a b c x hx := by
    obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
    have hg : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * SpinGaugeMonoid.gaugePart (B.liftedTransition b c) (𝒜.transition a b x) = z.2.2 * SpinGaugeMonoid.gaugePart (B.liftedTransition a c) x :=
      congrArg (fun t : SpinGaugeMonoid r s => t.2.2) hev.self_of_nhds
    ext1 y
    rw [ContinuousLinearMap.mul_apply, ambientAlgebraCocycle_apply, ambientAlgebraCocycle_apply, ambientAlgebraCocycle_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    set g1 := SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x
    set g2 := SpinGaugeMonoid.gaugePart (B.liftedTransition b c) (𝒜.transition a b x)
    set g3 := SpinGaugeMonoid.gaugePart (B.liftedTransition a c) x
    have e : g1 * (g2 * GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s y * star g2) * star g1 =
        (g1 * g2) * GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s y * star (g1 * g2) := by
      rw [star_mul]; simp only [mul_assoc]
    rw [e, hg, star_mul, show z.2.2 * g3 * GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s y * (star g3 * star z.2.2) =
      z.2.2 * (g3 * GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s y * star g3) * star z.2.2 by simp only [mul_assoc], mul_mul_star_eq_of_isIneffectiveCentral hz]

end OrthogonalTransitionCocycles
end MonopoleEquations
