import MonopoleEquations.SectionSpacesAndFibreAlgebras.SpinGaugeConjugationNaturality
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SpinGaugeOperatorTuple

section
variable {W R : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedRing R] [NormedAlgebra ℝ R]
theorem isParallel_of_conj {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) (φ : W →L[ℝ] R) (ψ : R →L[ℝ] W)
    {K Ks : RealFourSpace → R} {J J' : RealFourSpace → Fin 4 → R} {κ : RealFourSpace → W →L[ℝ] W} {Γ Γ' : Connection W}
    (hφψ : ∀ z, φ (ψ z) = z) (hK : ContDiffOn ℝ ∞ K U) (hKs : ContDiffOn ℝ ∞ Ks U)
    (h1 : ∀ x ∈ U, K x * Ks x = 1) (h2 : ∀ x ∈ U, Ks x * K x = 1) (hκs : ContDiffOn ℝ ∞ κ U)
    (hκ : ∀ x ∈ U, ∀ w, κ x w = ψ (K x * φ w * Ks x))
    (hΓ : ∀ x ∈ U, ∀ i w, Γ x i w = ψ (J x i * φ w - φ w * J x i))
    (hΓ' : ∀ x ∈ U, ∀ i w, Γ' x i w = ψ (J' x i * φ w - φ w * J' x i))
    (hd : ∀ x ∈ U, ∀ i, e.directionalDeriv i K x + J x i * K x = K x * J' x i) : IsParallel e U Γ' Γ κ := by
  refine ⟨hκs, fun x hx i => ContinuousLinearMap.ext fun w => ?_⟩
  have hn := hU.mem_nhds hx
  have dK : DifferentiableAt ℝ K x := (hK.contDiffAt hn).differentiableAt (by simp)
  have dKs : DifferentiableAt ℝ Ks x := (hKs.contDiffAt hn).differentiableAt (by simp)
  have dκ : DifferentiableAt ℝ κ x := (hκs.contDiffAt hn).differentiableAt (by simp)
  have e1 : e.directionalDeriv i κ x w = ψ (e.directionalDeriv i K x * φ w * Ks x + K x * φ w * e.directionalDeriv i Ks x) := by
    have a1 := Frame.directionalDeriv_clm_apply (e := e) dκ (differentiableAt_const w) i
    rw [Frame.directionalDeriv_const, map_zero, add_zero] at a1
    rw [← a1, Frame.eqOn_directionalDeriv hU (g := fun y => ψ (K y * φ w * Ks y)) (fun y hy => hκ y hy w) i hx,
      Frame.directionalDeriv_continuousLinearMap ψ ((dK.mul_const _).fun_mul dKs), Frame.directionalDeriv_mul (dK.mul_const _) dKs,
      Frame.directionalDeriv_mul dK (differentiableAt_const _), Frame.directionalDeriv_const, mul_zero, add_zero]
  have e2 : e.directionalDeriv i Ks x * K x + Ks x * e.directionalDeriv i K x = 0 := by
    rw [← Frame.directionalDeriv_mul dKs dK, Frame.eqOn_directionalDeriv hU (g := fun _ => 1) (fun y hy => h2 y hy) i hx,
      Frame.directionalDeriv_const]
  have e3 : e.directionalDeriv i K x = K x * J' x i - J x i * K x := eq_sub_of_add_eq (hd x hx i)
  have e4 : e.directionalDeriv i Ks x = Ks x * J x i - J' x i * Ks x := by
    have a1 : e.directionalDeriv i Ks x * K x = -(Ks x * e.directionalDeriv i K x) := eq_neg_of_add_eq_zero_left e2
    have a2 : e.directionalDeriv i Ks x = e.directionalDeriv i Ks x * K x * Ks x := by rw [mul_assoc, h1 x hx, mul_one]
    rw [a2, a1, e3, mul_sub, ← mul_assoc, h2 x hx, one_mul, neg_sub, sub_mul, mul_assoc, mul_assoc,
      h1 x hx, mul_one]
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, hΓ x hx,
    hΓ' x hx, hκ x hx, hκ x hx, hφψ, hφψ, ← map_add, e3, e4]
  congr 1
  noncomm_ring
theorem directionalDeriv_prodMk {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
    [NormedSpace ℝ A'] {e : Frame} {x : RealFourSpace} {f : RealFourSpace → A} {g : RealFourSpace → A'} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    e.directionalDeriv i (fun y => (f y, g y)) x = (e.directionalDeriv i f x, e.directionalDeriv i g x) := by
  unfold Frame.directionalDeriv; rw [hf.fderiv_prodMk hg]; rfl
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {k : SpinGaugeMonoid r s}
omit [FiniteDimensional ℝ V] in
theorem equationQuadraticPart_actOnConfig [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s))
    (hsd : ∀ T, selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (selfDualComponents _ (antisymmetrize _ T)) =
      selfDualComponents _ (antisymmetrize _ (pullbackTensorMap (spinAction k) (pullbackTensorMap (spinAction k) (InfinitesimalGaugeAlgebra.adjointAction k.2.2)) T))) (c : GaugeFactor r s → ℝ)
    (u v : ConfigurationFibre r s V) : P.equationQuadraticPart c (actOnConfig P k u) (actOnConfig P k v) = actOnEquation P k (P.equationQuadraticPart c u v) := by
  refine orthogonalSum_ext ?_ ?_
  · change (1 / 2 : ℝ) • selfDualComponents _ (antisymmetrize _ (bilinearTensor InfinitesimalGaugeAlgebra.bracket (pullbackTensorMap (spinAction k) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.fst)
        (pullbackTensorMap (spinAction k) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst))) - P.scaledMomentMap c (P.positiveAction k u.snd) (P.positiveAction k v.snd) =
      selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) ((1 / 2 : ℝ) • selfDualComponents _ (antisymmetrize _ (bilinearTensor InfinitesimalGaugeAlgebra.bracket u.fst v.fst)) -
        P.scaledMomentMap c u.snd v.snd)
    rw [map_sub, map_smul, hsd, bilinearTensor_cotangentTensorMap _ (InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary (snd_snd_mem_unitary hk)),
      ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP hk).2.2.2.2.2.2.2]
  · exact congrArg (fun z => z.snd) ((Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant c v.snd u.fst u.snd hP hk)
omit [FiniteDimensional ℝ V] in
theorem gaugeFixingQuadraticPart_actOnConfig [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s))
    (u v : ConfigurationFibre r s V) : P.gaugeFixingQuadraticPart (actOnConfig P k u) (actOnConfig P k v) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (P.gaugeFixingQuadraticPart u v) := by
  have h : -P.infinitesimalActionDual (P.positiveAction k u.snd) (P.positiveAction k v.snd) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (-P.infinitesimalActionDual u.snd v.snd) :=
    congrArg (fun z => z.fst.fst) ((Fact.out : PrincipalSymbolEquivariance).zerothOrderDeformation_equivariant 0 u.snd u.fst v.snd hP hk)
  obtain ⟨-, -, -, h1, h2, -⟩ := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP hk
  have h' := trace_cotangentTensorMap_leftRightMulCLM h1 h2 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (bilinearTensor InfinitesimalGaugeAlgebra.bracket u.fst v.fst)
  rw [← bilinearTensor_cotangentTensorMap _ (InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary (snd_snd_mem_unitary hk))] at h'
  change -∑ i, bilinearTensor InfinitesimalGaugeAlgebra.bracket (pullbackTensorMap (spinAction k) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.fst) (pullbackTensorMap (spinAction k) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst) i i -
    P.infinitesimalActionDual (P.positiveAction k u.snd) (P.positiveAction k v.snd) =
    InfinitesimalGaugeAlgebra.adjointAction k.2.2 (-∑ i, bilinearTensor InfinitesimalGaugeAlgebra.bracket u.fst v.fst i i - P.infinitesimalActionDual u.snd v.snd)
  rw [sub_eq_add_neg, sub_eq_add_neg, map_add, ← h, map_neg, ← h']; rfl

theorem directionalDeriv_add_gaugeTransform_mul {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g U)
    (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) (A : GaugePotential r s) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    e.directionalDeriv i g x + InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) * g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) := by
  have dg : DifferentiableAt ℝ g x := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have ds : e.directionalDeriv i (fun y => star (g y)) x = star (e.directionalDeriv i g x) :=
    Frame.directionalDeriv_continuousLinearMap (GaugeAlgebraBracketFormulas.starCLM (r := r) (s := s)) dg i
  have dgs : DifferentiableAt ℝ (fun y => star (g y)) x :=
    (GaugeAlgebraBracketFormulas.starCLM (r := r) (s := s)).differentiableAt.comp x dg
  have e2 : e.directionalDeriv i g x * star (g x) + g x * star (e.directionalDeriv i g x) = 0 := by
    rw [← ds, ← Frame.directionalDeriv_mul dg dgs,
      Frame.eqOn_directionalDeriv hU (g := fun _ => 1) (fun y hy => (hu y hy).2) i hx, Frame.directionalDeriv_const]
  have e3 : star (e.directionalDeriv i g x * star (g x)) = -(e.directionalDeriv i g x * star (g x)) := by
    rw [star_mul, star_star]; exact eq_neg_of_add_eq_zero_right e2
  change _ + InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x))) * g x = _
  rw [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg e3, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, sub_mul, mul_mul_mul_eq_of_mul_eq_one (hu x hx).1, mul_assoc, (hu x hx).1,
    mul_one, add_sub_cancel]
end SpinGaugeOperatorTuple
end MonopoleEquations
