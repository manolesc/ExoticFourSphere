import MonopoleEquations.WeightedAnalysis.GaugeTransformationAmbientAlgebra
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformationDecay
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A'']
theorem isScaledDerivBounded_clm_comp [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p (fun z => L (f z)) := ((Fact.out : ScaledDerivBoundedCalculus) A A' A').2.2.2.2.1 L p f h
theorem isScaledDerivBounded_bilinear [Fact ScaledDerivBoundedCalculus] (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} {f : ℂ → A} {g : ℂ → A'}
    (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded q g) : IsScaledDerivBounded (p + q) (fun z => L (f z) (g z)) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A'').2.2.2.2.2.1 L p q f g hf hg
theorem isScaledDerivBounded_prodMk [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} {g : ℂ → A'} (hf : IsScaledDerivBounded p f) (hg : IsScaledDerivBounded p g) :
    IsScaledDerivBounded p (fun z => (f z, g z)) := ((Fact.out : ScaledDerivBoundedCalculus) A A' A').2.2.2.2.2.2.1 p f g hf hg
theorem isScaledDerivBounded_lengthScale_smul_fderiv [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) :
    IsScaledDerivBounded p (fun z => lengthScale z • fderiv ℝ f z) := (((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.2.1 p f h).2.2.1
theorem isScaledDerivBounded_congr [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f g : ℂ → A} (h : IsScaledDerivBounded p f) (he : ∀ z, f z = g z) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p f g h (fun z _ => he z)
theorem isScaledDerivBounded_smul [Fact ScaledDerivBoundedCalculus] {p q : ℝ} {c : ℂ → ℝ} {f : ℂ → A} (hc : IsScaledDerivBounded p c) (hf : IsScaledDerivBounded q f) :
    IsScaledDerivBounded (p + q) (fun z => c z • f z) :=
  isScaledDerivBounded_congr (isScaledDerivBounded_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hc hf) (fun z => by simp)
theorem isScaledDerivBounded_lengthScale_smul_fderiv_apply [Fact ScaledDerivBoundedCalculus] {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) (v : ℂ) :
    IsScaledDerivBounded p (fun z => lengthScale z • fderiv ℝ f z v) :=
  isScaledDerivBounded_congr (isScaledDerivBounded_clm_comp (ContinuousLinearMap.apply ℝ A v) (isScaledDerivBounded_lengthScale_smul_fderiv h)) (fun z => by simp)
end

def commutatorCLM (Y : GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 :=
  ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2) Y - (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip Y
theorem commutatorCLM_apply (Y G : GaugeAmbientAlgebra 2 2) : commutatorCLM Y G = Y * G - G * Y := by simp [commutatorCLM]

def scaledLogDerivWeight (i : Fin 2) (z : ℂ) : ℝ := lengthScale z * fderiv ℝ connectionWeight z (coordDirection i) / connectionWeight z
def conjugatedCovariantDerivNearTip (y : Fin 4 → ℝ) (G : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2 :=
  (lengthScale z • fderiv ℝ G z 1 + (z.im / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (G z) + scaledLogDerivWeight 0 z • G z,
   lengthScale z • fderiv ℝ G z Complex.I - (z.re / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (G z) + scaledLogDerivWeight 1 z • G z)

theorem isScaledDerivBounded_conjugatedCovariantDerivNearTip [Fact ScaledDerivBoundedCalculus] [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact WeightProperties] (y : Fin 4 → ℝ) {G : ℂ → GaugeAmbientAlgebra 2 2}
    (hG : IsScaledDerivBounded 0 G) : IsScaledDerivBounded 0 (conjugatedCovariantDerivNearTip y G) := by
  have hre : IsScaledDerivBounded 0 (fun z : ℂ => z.re / ‖z‖) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.2.2.1
  have him : IsScaledDerivBounded 0 (fun z : ℂ => z.im / ‖z‖) := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.2.2.2.2.2.2.2
  have he : ∀ i, IsScaledDerivBounded 0 (scaledLogDerivWeight i) := fun i => (Fact.out : WeightClassProperties).2.2.2.2.2.1 connectionWeight (Fact.out : WeightProperties).2.2.1 i
  have hK : IsScaledDerivBounded 0 (fun z => commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (G z)) := isScaledDerivBounded_clm_comp _ hG
  have h1 := ((isScaledDerivBounded_lengthScale_smul_fderiv_apply hG 1).add (by simpa using isScaledDerivBounded_smul him hK)).add
    (by simpa using isScaledDerivBounded_smul (he 0) hG)
  have hB : IsScaledDerivBounded 0 (fun z => (z.re / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (G z)) := by
    simpa using isScaledDerivBounded_smul hre hK
  have hC : IsScaledDerivBounded 0 (fun z => scaledLogDerivWeight 1 z • G z) := by simpa using isScaledDerivBounded_smul (he 1) hG
  have h2 := ((isScaledDerivBounded_lengthScale_smul_fderiv_apply hG Complex.I).add (hB.smul (-1))).add hC
  exact isScaledDerivBounded_congr (isScaledDerivBounded_prodMk h1 h2) (fun z => by simp [conjugatedCovariantDerivNearTip, sub_eq_add_neg])


theorem differentiableAt_of_isScaledDerivBounded {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f)
    {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ f z :=
  (h.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)

theorem fderiv_toAmbientAlgebraCLM_comp_apply {f : ℂ → ModelFibreAlgebra} {z : ℂ} (hd : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun x => toAmbientAlgebraCLM (f x)) z v = toAmbientAlgebraCLM (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun x => toAmbientAlgebraCLM (f x)) (toAmbientAlgebraCLM.comp (fderiv ℝ f z)) z :=
    toAmbientAlgebraCLM.hasFDerivAt.comp z hd.hasFDerivAt
  rw [h.fderiv]; rfl

theorem toAmbientAlgebraCLM_fibreCommutator [Fact FieldComponentProperties] (ξ : GaugeAlgebra) (p : ModelFibreAlgebra) :
    toAmbientAlgebraCLM (fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) p) = commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (toAmbientAlgebraCLM p) := by
  have h : fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) p = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ).mul p - p.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) :=
    ((Fact.out : FieldComponentProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _).2
  rw [h, map_sub, toAmbientAlgebraCLM_apply, toAmbientAlgebraCLM_apply, toAmbientAlgebraCLM_apply, gaugePart_mul, gaugePart_mul, gaugePart_infinitesimalToFibreAlgebra, commutatorCLM_apply]

theorem covariantDeriv_fibreAlgebraAngularTransport_eq_zero [Fact TipParallelSectionProperties] [Fact FieldComponentProperties] {D : CouplingPath} (hD : D.IsAdmissible) {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) (s : ℝ)
    {z : ℂ} (hz : z ∈ originComplement) :
    ‖z‖ • fderiv ℝ (fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w x)) z 1 +
        (z.im / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s))) (toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w z)) = 0 ∧
    ‖z‖ • fderiv ℝ (fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w x)) z Complex.I -
        (z.re / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s))) (toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w z)) = 0 := by
  have hP := ((Fact.out : TipParallelSectionProperties) D hD).2.1 w hw
  have hd : DifferentiableAt ℝ (D.fibreAlgebraAngularTransport w) z := differentiableAt_of_isScaledDerivBounded hP.2.2.2.2.1 hz
  obtain ⟨-, hrad, -, hrot⟩ := hP.2.2.2.2.2 z hz
  have hz0 : z ≠ 0 := hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz0
  set C := commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s))) (toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w z))
  have hC : fderiv ℝ (fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w x)) z (Complex.I * z) = C := by
    rw [fderiv_toAmbientAlgebraCLM_comp_apply hd, hrot s, toAmbientAlgebraCLM_fibreCommutator]
  have hR : fderiv ℝ (fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w x)) z z = 0 := by rw [fderiv_toAmbientAlgebraCLM_comp_apply hd, hrad, map_zero]
  have e1 : fderiv ℝ (fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w x)) z 1 = fderiv ℝ (fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w x)) z
      ((z.re / ‖z‖ ^ 2) • z - (z.im / ‖z‖ ^ 2) • (Complex.I * z)) := by rw [← one_eq_smul_sub_smul_I_mul z hz0]
  have e2 : fderiv ℝ (fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w x)) z Complex.I = fderiv ℝ (fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport w x)) z
      ((z.im / ‖z‖ ^ 2) • z + (z.re / ‖z‖ ^ 2) • (Complex.I * z)) := by rw [← complexI_eq_smul_add_smul_I_mul z hz0]
  have k1 : ‖z‖ * (z.im / ‖z‖ ^ 2) = z.im / ‖z‖ := by field_simp
  have k2 : ‖z‖ * (z.re / ‖z‖ ^ 2) = z.re / ‖z‖ := by field_simp
  constructor
  · rw [e1, map_sub, map_smul, map_smul, hR, hC, smul_zero, zero_sub, smul_neg, smul_smul, k1,
      neg_add_cancel]
  · rw [e2, map_add, map_smul, map_smul, hR, hC, smul_zero, zero_add, smul_smul, k2, sub_self]

theorem scaledCovariantDeriv_gaugeTransformation_of_norm_lt_half [Fact TipParallelSectionProperties] [Fact FieldComponentProperties] [Fact ScaleFunctionsProperties] [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace)
    (hc : scalarPart g = 1) (s : ℝ) {z : ℂ} (hz : z ≠ 0) (hz2 : ‖z‖ < 1 / 2) :
    scaledCovariantDeriv (D.torusParameter s) (gaugeTransformation g) z = connectionWeight z • conjugatedCovariantDerivNearTip (D.torusParameter s) (fun x => toAmbientAlgebraCLM (g.2.1 x)) z := by
  have hw : limitValue g ∈ D.fibreAlgebraLimitSubspace := g.1.snd.2
  have hO : z ∈ originComplement := hz
  have hPbdd := (((Fact.out : TipParallelSectionProperties) D hD).2.1 (limitValue g) hw).2.2.2.2.1
  obtain ⟨hA1, hA2⟩ := covariantDeriv_fibreAlgebraAngularTransport_eq_zero hD hw s hO
  set P : ℂ → GaugeAmbientAlgebra 2 2 := fun x => toAmbientAlgebraCLM (D.fibreAlgebraAngularTransport (limitValue g) x) with hPdef
  set Γ : ℂ → GaugeAmbientAlgebra 2 2 := fun x => toAmbientAlgebraCLM (g.2.1 x) with hΓdef
  set Y := InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s))
  have hF : ∀ x, gaugeTransformation g x = 1 + diskCutoff x • P x + connectionWeight x • Γ x := fun x => by
    show (fibreAlgebraFunction g x).gaugePart = _
    rw [← toAmbientAlgebraCLM_apply]
    simp only [fibreAlgebraFunction, map_add, map_smul, hc, one_smul, hPdef, hΓdef]
    rw [toAmbientAlgebraCLM_apply fibreOne, gaugePart_fibreOne]
  have hchi : ∀ x : ℂ, ‖x‖ ≤ 1 / 2 → diskCutoff x = 1 := fun x hx => ((Fact.out : ScaleFunctionsProperties).2.1 x).2.2.1 hx
  have hev : gaugeTransformation g =ᶠ[𝓝 z] fun x => 1 + P x + connectionWeight x • Γ x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) (1 / 2) by simpa using hz2)]
      with x hx
    rw [hF x, hchi x (by simpa using (le_of_lt (mem_ball_zero_iff.1 hx))), one_smul]
  have hFz : gaugeTransformation g z = 1 + P z + connectionWeight z • Γ z := by rw [hF z, hchi z hz2.le, one_smul]
  have hdP : DifferentiableAt ℝ P z := toAmbientAlgebraCLM.differentiableAt.comp z (differentiableAt_of_isScaledDerivBounded hPbdd hO)
  have hdΓ : DifferentiableAt ℝ Γ z := toAmbientAlgebraCLM.differentiableAt.comp z (differentiableAt_of_isScaledDerivBounded (g.2.2.1 0) hO)
  have hdω : DifferentiableAt ℝ connectionWeight z := differentiableAt_of_isScaledDerivBounded (Fact.out : WeightProperties).2.2.2.1 hO
  have hder : ∀ v, fderiv ℝ (gaugeTransformation g) z v = fderiv ℝ P z v + (connectionWeight z • fderiv ℝ Γ z v + fderiv ℝ connectionWeight z v • Γ z) := by
    intro v
    have h : HasFDerivAt (fun x => 1 + P x + connectionWeight x • Γ x)
        (fderiv ℝ P z + (connectionWeight z • fderiv ℝ Γ z + (fderiv ℝ connectionWeight z).smulRight (Γ z))) z :=
      (hdP.hasFDerivAt.const_add 1).add (hdω.hasFDerivAt.smul hdΓ.hasFDerivAt)
    rw [hev.fderiv_eq, h.fderiv]
    simp
  have hell : lengthScale z = ‖z‖ := (((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hO).2.2 hz2.le).1
  have hωpos : 0 < connectionWeight z := (Fact.out : WeightProperties).2.2.1.pos z hO
  have hk : ∀ i, connectionWeight z • (scaledLogDerivWeight i z • Γ z) = (‖z‖ * fderiv ℝ connectionWeight z (coordDirection i)) • Γ z := fun i => by
    rw [smul_smul, scaledLogDerivWeight, hell]; congr 1; field_simp
  have d0 : coordDirection 0 = 1 := rfl
  have d1 : coordDirection 1 = Complex.I := rfl
  have hk0 := hk 0
  have hk1 := hk 1
  rw [d0] at hk0
  rw [d1] at hk1
  have hA1' : ‖z‖ • fderiv ℝ P z 1 + (z.im / ‖z‖) •
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s)) * P z - P z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s))) = 0 := by rw [← commutatorCLM_apply]; exact hA1
  have hA2' : ‖z‖ • fderiv ℝ P z Complex.I - (z.re / ‖z‖) •
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s)) * P z - P z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s))) = 0 := by rw [← commutatorCLM_apply]; exact hA2
  refine Prod.ext ?_ ?_
  · simp only [scaledCovariantDeriv, conjugatedCovariantDerivNearTip, Prod.smul_fst]
    rw [hder 1, hFz, hell]
    simp only [commutatorCLM_apply, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    clear_value P Γ
    linear_combination (norm := module) hA1' - hk0
  · simp only [scaledCovariantDeriv, conjugatedCovariantDerivNearTip, Prod.smul_snd]
    rw [hder Complex.I, hFz, hell]
    simp only [commutatorCLM_apply, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    clear_value P Γ
    linear_combination (norm := module) hA2' - hk1

end GaugeTransformationDecay
end MonopoleEquations
