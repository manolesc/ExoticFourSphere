import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExtendedZeroSolution
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedConfigurationCorrespondence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem inner_map_map_of_norm_eq (T : V →L[ℝ] V) (h : ∀ v, ‖T v‖ = ‖v‖) (v w : V) : ⟪T v, T w⟫ = ⟪v, w⟫ :=
  LinearIsometry.inner_map_map (⟨(T : V →ₗ[ℝ] V), h⟩ : V →ₗᵢ[ℝ] V) v w

theorem map_positiveAction_of_isEquivariantProjection {L : V →L[ℝ] V} (hL : P.IsEquivariantProjection L) (k : SpinGaugeMonoid r s) (w : V) :
    L (P.positiveAction k w) = P.positiveAction k (L w) := by
  obtain ⟨-, -, hq, ha⟩ := hL
  have e1 := congrArg (fun T : V →L[ℝ] V => T (P.groupAction k.2.2 w)) (hq k.1)
  have e2 := congrArg (fun T : V →L[ℝ] V => T w) (ha k.2.2)
  simp only [ContinuousLinearMap.mul_apply] at e1 e2
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, e1, e2]

theorem isContinuous_inner_projection_snd (hBA : HasAssociatedBundleCocycles) (hP : P.IsQuaternionicUnitary) {L : V →L[ℝ] V} (hL : P.IsEquivariantProjection L) (u v : B.configCocycle.smoothSections) :
    𝒜.IsContinuous fun a x => ⟪L (u.1 a x).snd, L (v.1 a x).snd⟫ := by
  have hv : B.positiveActionCocycle.IsOrthogonalCocycle := (hBA (B := B) B.positiveActionCocycle hP).positiveActionCocycle_isOrthogonalCocycle
  refine ⟨fun a b x hx => ?_, fun a => ?_⟩
  · have hu := u.2.1.2 a b x hx
    have hv' := v.2.1.2 a b x hx
    have e1 : (u.1 a x).snd = B.positiveActionCocycle a b x (u.1 b (𝒜.transition a b x)).snd := by rw [hu]; rfl
    have e2 : (v.1 a x).snd = B.positiveActionCocycle a b x (v.1 b (𝒜.transition a b x)).snd := by rw [hv']; rfl
    show ⟪L (u.1 a x).snd, L (v.1 a x).snd⟫ = ⟪L (u.1 b _).snd, L (v.1 b _).snd⟫
    rw [e1, e2]
    simp only [LiftedPrincipalBundle.positiveActionCocycle, map_positiveAction_of_isEquivariantProjection hL]
    exact inner_map_map_of_norm_eq _ (hv.norm_apply_eq a b x hx) _ _
  · have c1 : ContinuousOn (fun x => L (u.1 a x).snd) (𝒜.chartTarget a) :=
      ((L.comp (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)).continuous).comp_continuousOn (u.2.1.1 a).continuousOn
    have c2 : ContinuousOn (fun x => L (v.1 a x).snd) (𝒜.chartTarget a) :=
      ((L.comp (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)).continuous).comp_continuousOn (v.2.1.1 a).continuousOn
    exact c1.inner c2

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩

theorem isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => (hf.2 a).const_smul c⟩

variable (𝒟 : DeformationPath B)

theorem hasDerivAt_blockSqNorms (hMA : IntegralPropertiesHold) (hBA : HasAssociatedBundleCocycles) (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (t : ℝ)
    (u v : B.configCocycle.smoothSections) :
    HasDerivAt (fun s : ℝ => E.blockSqNorms (𝒟.metric t) (𝒟.configuration t (u + s • v).1))
      (E.blockSqNormsDeriv (𝒟.metric t) (𝒟.configuration t u.1) v.1) 0 := by
  have hG := hMA (𝒟.metric t).frameGeometry
  rw [hasDerivAt_pi]
  intro β
  have hL := hE.blocks.isEquivariantProjection β
  set f0 : 𝒜.LocalFamily ℝ := fun a x => ⟪E.blockProjection β (u.1 a x).snd, E.blockProjection β (u.1 a x).snd⟫
  set f1 : 𝒜.LocalFamily ℝ := fun a x => ⟪E.blockProjection β (u.1 a x).snd, E.blockProjection β (v.1 a x).snd⟫
  set f2 : 𝒜.LocalFamily ℝ := fun a x => ⟪E.blockProjection β (v.1 a x).snd, E.blockProjection β (v.1 a x).snd⟫
  have c0 : 𝒜.IsContinuous f0 := isContinuous_inner_projection_snd hBA hP hL u u
  have c1 : 𝒜.IsContinuous f1 := isContinuous_inner_projection_snd hBA hP hL u v
  have c2 : 𝒜.IsContinuous f2 := isContinuous_inner_projection_snd hBA hP hL v v
  have e : (fun s : ℝ => E.blockSqNorms (𝒟.metric t) (𝒟.configuration t (u + s • v).1) β) = fun s =>
      (𝒟.metric t).frameGeometry.integral f0 + (s * 2) * (𝒟.metric t).frameGeometry.integral f1 + (s * s) * (𝒟.metric t).frameGeometry.integral f2 := by
    funext s
    have ep : (fun a x => ‖E.blockProjection β ((𝒟.configuration t (u + s • v).1).matterField a x)‖ ^ 2) =
        fun a x => (f0 a x + (s * 2) * f1 a x) + (s * s) * f2 a x := by
      funext a x
      show ‖E.blockProjection β ((u + s • v).1 a x).snd‖ ^ 2 = _
      simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, WithLp.add_snd,
        WithLp.smul_snd, map_add, map_smul, f0, f1, f2]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [real_inner_comm (E.blockProjection β (v.1 a x).snd) (E.blockProjection β (u.1 a x).snd)]
      ring
    show (𝒟.metric t).frameGeometry.integral (fun a x => ‖E.blockProjection β ((𝒟.configuration t (u + s • v).1).matterField a x)‖ ^ 2) = _
    rw [ep, hG.integral_add (isContinuous_add c0 (isContinuous_const_mul _ c1)) (isContinuous_const_mul _ c2), hG.integral_add c0 (isContinuous_const_mul _ c1),
      hG.integral_const_mul, hG.integral_const_mul]
  rw [e]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (2 : ℝ)).mul_const ((𝒟.metric t).frameGeometry.integral f1)
  have h2 := ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const ((𝒟.metric t).frameGeometry.integral f2)
  have h := ((hasDerivAt_const (0 : ℝ) ((𝒟.metric t).frameGeometry.integral f0)).add h1).add h2
  refine h.congr_deriv ?_
  show _ = 2 * (𝒟.metric t).frameGeometry.integral f1
  simp only [id_eq]
  ring

theorem hasDerivAt_constraint (hMA : IntegralPropertiesHold) (hBA : HasAssociatedBundleCocycles) (hP : P.IsQuaternionicUnitary) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P)
    {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections} {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace E.numConstraints} (hσ : 𝒟.IsGeometricExtension E σ κ) (t : ℝ)
    (u v : B.configCocycle.smoothSections) :
    HasDerivAt (fun s : ℝ => κ t (u + s • v))
      ((EuclideanSpace.equiv (Fin E.numConstraints) ℝ).symm
        (fderiv ℝ E.constraint (E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) (E.blockSqNormsDeriv (𝒟.metric t) (𝒟.configuration t u.1) v.1))) 0 := by
  have hn := hasDerivAt_blockSqNorms 𝒟 hMA hBA hP hE t u v
  have hd : DifferentiableAt ℝ E.constraint (E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) :=
    (hE.contDiff_weight_constraint.2.differentiable (by simp)).differentiableAt
  have h0 : (fun s : ℝ => E.blockSqNorms (𝒟.metric t) (𝒟.configuration t (u + s • v).1)) 0 = E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1) := by
    simp
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hn h0.symm
  have hc2 := (EuclideanSpace.equiv (Fin E.numConstraints) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have e : (fun s : ℝ => κ t (u + s • v)) =
      (EuclideanSpace.equiv (Fin E.numConstraints) ℝ).symm.toContinuousLinearMap ∘
        (E.constraint ∘ fun s : ℝ => E.blockSqNorms (𝒟.metric t) (𝒟.configuration t (u + s • v).1)) := by
    funext s
    ext j
    simp [hσ.constraint_eq]
  rw [e]
  simpa using hc2

end ExtendedConfigurationCorrespondence
end MonopoleEquations
