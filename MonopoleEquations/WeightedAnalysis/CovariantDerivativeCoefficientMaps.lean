import MonopoleEquations.WeightedAnalysis.LinearizedEquationCoefficientMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.EquationCoefficientMaps
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem differentiableAt_of_isScaledDerivBounded {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℝ} {f : ℂ → A} (hf : IsScaledDerivBounded p f)
    {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  ((hf.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp))

variable (D : CouplingPath) (hD : D.IsAdmissible) [Fact ScaledDerivBoundedCalculus] [Fact TipParallelSectionProperties] [Fact CovariantDerivExplicitForm] [Fact StandardScaleOperatorBounds] [Fact ScaleFunctionsProperties] [Fact WeightProperties]
include hD

theorem isScaledDerivBounded_parallelSection {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) : IsScaledDerivBounded 0 (D.fibreAlgebraAngularTransport w) := by
  obtain ⟨-, h, -⟩ := (Fact.out : TipParallelSectionProperties) D hD; exact (h w hw).2.2.2.2.1

theorem exists_covariantDeriv_linear (sA : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)) (hsA : IsStandardScale sA) (sT : InnerProductScale (rapidEquivariantSubmodule fibreTensorNegationSymmetry)) (hsT : IsStandardScale sT) :
    ∃ nab : ℝ → D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule fibreTensorNegationSymmetry, ∀ s g, ∀ z ∈ originComplement, (nab s g).1 z = D.gaugeCovariantDerivative s (scalarPart g) (fibreAlgebraFunction g) z := by
  obtain ⟨γ, γs, B, hB, hγ, hBe, -, -, -, -, hL1, hlin, hone, hpar⟩ := (Fact.out : CovariantDerivExplicitForm) D hD
  have hchi : ContDiff ℝ ∞ diskCutoff := (Fact.out : ScaleFunctionsProperties).1
  have hωA : IsWeight connectionWeight := (Fact.out : WeightProperties).2.2.1
  have hdG2 : ∀ w ∈ D.fibreAlgebraLimitSubspace, ∀ z ∈ originComplement, DifferentiableAt ℝ (fun x => diskCutoff x • D.fibreAlgebraAngularTransport w x) z := fun w hw z hz =>
    ((hchi.differentiable (by simp)) z).smul (differentiableAt_of_isScaledDerivBounded (isScaledDerivBounded_parallelSection D hD hw) hz)
  have hd0 : ∀ z : ℂ, DifferentiableAt ℝ (0 : ℂ → ModelFibreAlgebra) z := fun z => differentiableAt_const _
  have h00 : ∀ s, ∀ z ∈ originComplement, D.gaugeCovariantDerivative s 0 0 z = 0 := fun s z hz => by
    have := hlin s 0 0 1 0 0 z hz (hd0 z) (hd0 z)
    simp only [mul_zero, add_zero, one_smul] at this
    calc D.gaugeCovariantDerivative s 0 0 z = (D.gaugeCovariantDerivative s 0 0 z + D.gaugeCovariantDerivative s 0 0 z) - D.gaugeCovariantDerivative s 0 0 z := by abel
      _ = 0 := by rw [← this, sub_self]
  have hsplit : ∀ s (g : D.FibreAlgebraSectionSpace), ∀ z ∈ originComplement, D.gaugeCovariantDerivative s (scalarPart g) (fibreAlgebraFunction g) z =
      D.gaugeCovariantDerivative s 0 (fun x => diskCutoff x • D.fibreAlgebraAngularTransport (limitValue g) x) z + D.gaugeCovariantDerivative s 0 (fun x => connectionWeight x • g.2.1 x) z := by
    intro s g z hz
    have hfn : fibreAlgebraFunction g = ((fun _ => scalarPart g • fibreOne) + (fun x => diskCutoff x • D.fibreAlgebraAngularTransport (limitValue g) x)) +
        (fun x => connectionWeight x • g.2.1 x) := by funext x; rfl
    have d1 : DifferentiableAt ℝ (fun _ : ℂ => scalarPart g • fibreOne) z := differentiableAt_const _
    have d2 := hdG2 (limitValue g) g.1.snd.2 z hz
    have d3 : DifferentiableAt ℝ (fun x => connectionWeight x • g.2.1 x) z :=
      ((hωA.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)).smul (rapidEquivariantSubmodule_differentiableAt g.2 hz)
    have hA := hlin s (scalarPart g) 0 1 _ _ z hz (d1.add d2) d3
    have hB' := hlin s (scalarPart g) 0 1 _ _ z hz d1 d2
    have hC := hlin s 0 1 (scalarPart g) 0 (fun _ => fibreOne) z hz (hd0 z) (differentiableAt_const _)
    simp only [mul_zero, add_zero, one_smul] at hA hB'
    simp only [zero_add, mul_one, hone s z hz, smul_zero, add_zero, h00 s z hz] at hC
    have hG1 : (scalarPart g • fun _ : ℂ => fibreOne) = fun _ => scalarPart g • fibreOne := by funext x; simp
    rw [hG1] at hC
    rw [hfn, hA, hB', hC, zero_add]
  have hex : ∀ s (g : D.FibreAlgebraSectionSpace), ∃ u : rapidEquivariantSubmodule fibreTensorNegationSymmetry, ∀ z ∈ originComplement, u.1 z = D.gaugeCovariantDerivative s (scalarPart g) (fibreAlgebraFunction g) z := by
    intro s g
    obtain ⟨P, hP⟩ := ((Fact.out : StandardScaleOperatorBounds) ModelFibreAlgebra fibreNegationSymmetry sA hsA FibreTensorSpace fibreTensorNegationSymmetry sT hsT).2.2.2.1 γ (B s) (isScaledDerivBounded_of_isScaledDerivBoundedFamily 0 hB s) hγ (hBe s)
    obtain ⟨u1, hu1⟩ := exists_rapidEquivariantSubmodule_eqOn (σ := fibreTensorNegationSymmetry) (fun z => D.gaugeCovariantDerivative s 0 (fun x => diskCutoff x • D.fibreAlgebraAngularTransport (limitValue g) x) z)
      (fun p => isScaledDerivBounded_of_isScaledDerivBoundedFamily p ((hpar (limitValue g) g.1.snd.2).1 p) s)
      (fun z hz => ((hpar (limitValue g) g.1.snd.2).2 s z hz).1)
    refine ⟨u1 + P g.2, fun z hz => ?_⟩
    rw [Submodule.coe_add, Pi.add_apply, hu1 z hz, hP g.2 z hz, hsplit s g z hz,
      ← ((hL1 s g.2.1 z hz (rapidEquivariantSubmodule_differentiableAt g.2 hz)).2)]
  have : ∀ s, ∃ L : D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule fibreTensorNegationSymmetry, ∀ g, ∀ z ∈ originComplement, (L g).1 z = D.gaugeCovariantDerivative s (scalarPart g) (fibreAlgebraFunction g) z := by
    intro s
    refine exists_linearMap_rapidEquivariantSubmodule_eqOn (fun g z => D.gaugeCovariantDerivative s (scalarPart g) (fibreAlgebraFunction g) z) (hex s) (fun g h z hz => ?_) (fun c g z hz => ?_)
    · have hf : fibreAlgebraFunction (g + h) = fibreAlgebraFunction g + (1 : ℝ) • fibreAlgebraFunction h := by funext x; rw [fibreAlgebraFunction_add D hD, one_smul]; rfl
      have := hlin s (scalarPart g) (scalarPart h) 1 (fibreAlgebraFunction g) (fibreAlgebraFunction h) z hz (differentiableAt_of_isScaledDerivBounded (isScaledDerivBounded_fibreAlgebraFunction D hD g) hz)
        (differentiableAt_of_isScaledDerivBounded (isScaledDerivBounded_fibreAlgebraFunction D hD h) hz)
      rw [one_mul] at this
      rw [scalarPart_add, hf, this, one_smul]
    · have hf : fibreAlgebraFunction (c • g) = 0 + c • fibreAlgebraFunction g := by funext x; rw [fibreAlgebraFunction_smul D hD]; simp
      have := hlin s 0 (scalarPart g) c 0 (fibreAlgebraFunction g) z hz (hd0 z) (differentiableAt_of_isScaledDerivBounded (isScaledDerivBounded_fibreAlgebraFunction D hD g) hz)
      rw [scalarPart_smul, hf, ← zero_add (c * scalarPart g), this, h00 s z hz, zero_add]
  choose L hL using this
  exact ⟨L, hL⟩

end MonopoleEquations.EquationCoefficientMaps
