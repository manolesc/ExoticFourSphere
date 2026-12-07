import MonopoleEquations.ConnectionsAndCurvature.SelfDualFieldStrength
import MonopoleEquations.ConnectionsAndCurvature.TopologicalChargeStatements
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeComputation

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}

theorem integral_congr (G : OrthonormalFrameMetric 𝒜) {F H : 𝒜.LocalFamily ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, F a x = H a x) :
    G.integral F = G.integral H := by
  unfold OrthonormalFrameMetric.integral
  congr 1
  funext p
  unfold FiniteAtlas.globalize
  exact h _ _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec)

theorem integral_family_const_mul (G : OrthonormalFrameMetric 𝒜) (c : ℝ) (F : 𝒜.LocalFamily ℝ) :
    G.integral (fun a x => c * F a x) = c * G.integral F := by
  unfold OrthonormalFrameMetric.integral FiniteAtlas.globalize
  exact integral_const_mul c _
end

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem topologicalCharge_eq_integral_curvature (hC : CurvatureOfInducedConnections) (hR : CurvatureTensorSymmetries) (hT : ConnectionTransitionCovariance) (hPE : ExistsConnection) (hCW : TopologicalChargeIndepConnection)
    {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (f : Fin r) (hP : P.IsQuaternionicUnitary)
    (hk : ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B.liftedTransition a b x).2.2.1 f = (B.liftedTransition a b x).1) :
    ∀ A, M.IsConnection A → 32 * Real.pi ^ 2 * M.topologicalCharge (.inl f) A = M.frameGeometry.integral fun a x =>
      ∑ i, ∑ j, ((M.frame a).curvatureSelfDualBlock x i j ^ 2 - (M.frame a).curvatureMixedBlock x i j ^ 2) := by
  intro A hA
  obtain ⟨A₀, hA₀, hA₀f⟩ := exists_isConnection_eq_selfDualConnectionForm hT hPE M f hP hk
  rw [hCW M hP hA hA₀ (.inl f)]
  have hI : M.frameGeometry.integral (fun a x => ∑ i, ∑ j, ((M.frame a).curvatureSelfDualBlock x i j ^ 2 - (M.frame a).curvatureMixedBlock x i j ^ 2)) =
      M.frameGeometry.integral (fun a x => 4 * topologicalChargeDensity (.inl f) (fieldStrength (M.frame a) (A₀ a) x)) :=
    integral_congr _ fun a x hx =>
      (topologicalChargeDensity_fieldStrength_inl hC hR (M.frame_isSmoothOn a) (hA₀.smooth a) (hA₀f a) hx).symm
  rw [hI, integral_family_const_mul]
  unfold CompatibleMetric.topologicalCharge
  have hpi : (Real.pi ^ 2) ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  field_simp
  ring

theorem topologicalCharge_eq_one (hC : CurvatureOfInducedConnections) (hR : CurvatureTensorSymmetries) (hT : ConnectionTransitionCovariance) (hPE : ExistsConnection)
    (hCWM : TopologicalChargeIndepMetric) (hRM : ClutchedBundleHasRoundMetric) (hMP : MetricJoinedToAnyMetric) (hVolScal : VolumeScalarCurvatureDependOnMetric) (hMF : ConstantCurvatureModels)
    (hRV : SphereVolumeEq) (hCW : TopologicalChargeIndepConnection) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (f : Fin r) (hP : P.IsQuaternionicUnitary)
    (hk : ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B.liftedTransition a b x).2.2.1 f = (B.liftedTransition a b x).1) (T : InversionChartPair X) :
    ∀ A, M.IsConnection A → M.topologicalCharge (.inl f) A = 1 := by
  intro A hA
  obtain ⟨hTU, -, -, B', -, -, M', hM'⟩ := hRM P T (fun _ => (1 : GaugeAmbientAlgebra r s)) hP
    ⟨contDiffOn_const, fun _ _ => (unitary (GaugeAmbientAlgebra r s)).one_mem⟩
  obtain ⟨N, hN, hN0, -, hNip⟩ := hMP M M'.frameGeometry
  obtain ⟨A₁, hA₁, -⟩ := exists_isConnection_eq_selfDualConnectionForm hT hPE (N 1) f hP hk
  have hdet : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < ((M.frame a).coframe x ∘L (N 1).frame a x).det := by
    intro a x hx
    have h1 := (hCWM hP).2 N hN 0 1 a x hx
    have h0 : ((N 0).frame a).coframe x = (M.frame a).coframe x := by
      simp only [Frame.coframe, hN0 0 le_rfl a hx]
    rwa [h0] at h1
  have hlev := ((hCWM hP).1 M (N 1) A hA).2 hdet A₁ hA₁ (.inl f)
  rw [← hlev]
  have h2 := topologicalCharge_eq_integral_curvature hC hR hT hPE hCW (N 1) f hP hk A₁ hA₁
  have hSame := hVolScal (N 1).frameGeometry M'.frameGeometry hNip
  have hcc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ((N 1).frame a).HasConstSectionalCurvature (𝒜.mapOverlap T.toFiniteAtlas id Set.univ a
      (Classical.choose (T.exists_mem_chart_source ((𝒜.chart a).symm x)))) 1 ∧
      x ∈ 𝒜.mapOverlap T.toFiniteAtlas id Set.univ a (Classical.choose (T.exists_mem_chart_source ((𝒜.chart a).symm x))) := by
    intro a x hx
    refine ⟨hMF.hasConstSectionalCurvature_of_isLocalIsometry (hSame.1 a _) ?_, hx, Set.mem_univ _, Classical.choose_spec (T.exists_mem_chart_source _)⟩
    intro y _ i j k l
    have := hMF.stereographicSphere_hasConstSectionalCurvature_one.2 y (Set.mem_univ y) i j k l
    simpa [CompatibleMetric.frameGeometry, hM'] using this
  have h12 : (N 1).frameGeometry.integral (fun a x =>
      ∑ i, ∑ j, (((N 1).frame a).curvatureSelfDualBlock x i j ^ 2 - ((N 1).frame a).curvatureMixedBlock x i j ^ 2)) =
      (N 1).frameGeometry.integral (fun a x => 12 * (fun _ _ => (1 : ℝ)) a x) := by
    apply integral_congr
    intro a x hx
    obtain ⟨hc, hxo⟩ := hcc a x hx
    have hK := hMF.curvatures_of_hasConstSectionalCurvature hc x hxo
    simp only [hK.2.2.1, hK.2.2.2.2]
    simp [Fin.sum_univ_three]
    norm_num
  have hvol : (N 1).frameGeometry.integral (fun _ _ => (1 : ℝ)) = M'.frameGeometry.integral (fun _ _ => (1 : ℝ)) := by
    unfold OrthonormalFrameMetric.integral FiniteAtlas.globalize
    rw [hSame.2.1]
  have hrv := hRV.2 T M'.frameGeometry (fun a => hM' a)
  rw [h12, integral_family_const_mul, hvol, hrv] at h2
  have hpi : (Real.pi ^ 2) ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  have : 32 * Real.pi ^ 2 * ((N 1).topologicalCharge (.inl f) A₁ - 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (by positivity)
  · linarith

end TopologicalChargeComputation
end MonopoleEquations
