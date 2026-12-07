import MonopoleEquations.BubbleTreeModels.VertexPairingLocalBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence
theorem contDiff_quaternion_re : ContDiff ℝ ∞ (fun p : ℍ => p.re) := by
  have h := (LinearMap.toContinuousLinearMap ({ toFun := fun p : ℍ => p.re, map_add' := fun _ _ => (by simp), map_smul' := fun _ _ => (by simp) } : ℍ →ₗ[ℝ] ℝ)).contDiff (n := ∞)
  exact h
theorem contDiff_quaternion_imI : ContDiff ℝ ∞ (fun p : ℍ => p.imI) := by
  have h := (LinearMap.toContinuousLinearMap ({ toFun := fun p : ℍ => p.imI, map_add' := fun _ _ => (by simp), map_smul' := fun _ _ => (by simp) } : ℍ →ₗ[ℝ] ℝ)).contDiff (n := ∞)
  exact h
theorem contDiff_quaternion_imJ : ContDiff ℝ ∞ (fun p : ℍ => p.imJ) := by
  have h := (LinearMap.toContinuousLinearMap ({ toFun := fun p : ℍ => p.imJ, map_add' := fun _ _ => (by simp), map_smul' := fun _ _ => (by simp) } : ℍ →ₗ[ℝ] ℝ)).contDiff (n := ∞)
  exact h
theorem contDiff_quaternion_imK : ContDiff ℝ ∞ (fun p : ℍ => p.imK) := by
  have h := (LinearMap.toContinuousLinearMap ({ toFun := fun p : ℍ => p.imK, map_add' := fun _ _ => (by simp), map_smul' := fun _ _ => (by simp) } : ℍ →ₗ[ℝ] ℝ)).contDiff (n := ∞)
  exact h
theorem contDiff_realFourSpace_apply (n : Fin 4) : ContDiff ℝ ∞ (fun w : RealFourSpace => w n) := (EuclideanSpace.proj n : RealFourSpace →L[ℝ] ℝ).contDiff
attribute [local fun_prop] contDiff_quaternion_re contDiff_quaternion_imI contDiff_quaternion_imJ contDiff_quaternion_imK contDiff_realFourSpace_apply
theorem contDiff_leftRightMulCLM_uncurry : ContDiff ℝ ∞ (fun t : ℍ × ℍ × RealFourSpace => leftRightMulCLM t.1 t.2.1 t.2.2) := by
  have e : (fun t : ℍ × ℍ × RealFourSpace => leftRightMulCLM t.1 t.2.1 t.2.2) =
      fun t => WithLp.toLp 2 (fun m => ∑ n, leftRightMulMatrix t.1 t.2.1 m n * t.2.2 n) := by
    ext t m; simp [leftRightMulCLM, piLpCLM_apply, piLpProj_apply]
  rw [e]
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun m => ContDiff.sum fun n _ => ?_)
  refine ContDiff.mul ?_ ((contDiff_realFourSpace_apply n).comp (by fun_prop))
  unfold leftRightMulMatrix
  fin_cases m <;> simp [quaternionCoords] <;> fun_prop

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem exists_root_same_chart_same_point (p : ThickeningChoice 𝒜 r s V) {ε₀ : ℝ} {k : ℕ} {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
    {n : ℕ} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts}
    {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
    {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    (v : Fin n) : ∃ r0, par r0 = none ∧ ch r0 = ch v ∧ ∀ x ∈ D, pt x r0 = pt x v := by
  suffices h : ∀ m, ∀ v : Fin n, v.val = m → ∃ r0, par r0 = none ∧ ch r0 = ch v ∧ ∀ x ∈ D, pt x r0 = pt x v from
    h v.val v rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv
    cases hp : par v with
    | none => exact ⟨v, hp, rfl, fun _ _ => rfl⟩
    | some u =>
      have hl := (hadm x₀ hx₀).parent_lt_and_basePoint_eq v u hp
      obtain ⟨r0, h1, h2, h3⟩ := ih u.val (by rw [← hv]; exact hl.1) u rfl
      exact ⟨r0, h1, h2.trans hl.2.2.1.symm, fun x hx => (h3 x hx).trans ((hadm x hx).parent_lt_and_basePoint_eq v u hp).2.1.symm⟩

theorem norm_attach_sub_le_mul_dist {d k N n : ℕ} {D : Set (StandardInnerSpace d)} {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V N} {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V N}
    {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s} {Cf : ℝ≥0}
    (h : LipschitzOnWith Cf (fun x => ((z x).time, (z x).spinorParameter, (z x).curvatureParameter, fun j => (χ0 x j).2, att x,
      fun v => (vx x v).energy)) D) (v : Fin n) :
    ∀ x ∈ D, ∀ x' ∈ D, ‖att x v - att x' v‖ ≤ Cf * dist x x' := fun x hx x' hx' => by
  have e := h.dist_le_mul x hx x' hx'
  rw [← dist_eq_norm]
  refine le_trans ?_ e
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_max_left _ _)
  exact dist_le_pi_dist (att x) (att x') v

end MonopoleEquations.MomentDistControlledDependence
