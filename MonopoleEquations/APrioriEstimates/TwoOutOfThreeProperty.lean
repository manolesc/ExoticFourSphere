import MonopoleEquations.APrioriEstimates.GeometryAndDegreeReduction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ContinuousMap
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

theorem reductionToGeometryAndDegree [Fact ExistsOrbitTubularNeighborhood] [Fact DegreeEqBoostedPinnedDegree] [Fact ExistsComparisonPathOfQuantitativeControl] [Fact ExistsSignApproximationEnlargement] [Fact ExistsConformalCompatibleMetric] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    ReductionToGeometryAndDegree := by
  intro TP hG hE
  obtain ⟨W, K₀, hWo, hWc, hK₀, hK₀W, hG⟩ := hG
  obtain ⟨K, C₀, hK, hK₀K, hKW, hC₀, hOne⟩ := (Fact.out : ExistsSignApproximationEnlargement) W K₀ hWo hWc hK₀ hK₀W
  obtain ⟨C, hC, hG⟩ := hG K hK hK₀K hKW
  obtain ⟨δ₀, n, -, hT⟩ := (Fact.out : ExistsOrbitTubularNeighborhood) 1 one_pos
  obtain ⟨δ₁, hδ₁, j, hj, hCh⟩ := (Fact.out : DegreeEqBoostedPinnedDegree) δ₀ n hT C
  obtain ⟨δ₂, hδ₂, R₀, hE⟩ := hE δ₀ n hT C hC
  have hδ₀ := hT.radius_pos_and_le.1
  set δ := min δ₀ (min δ₁ δ₂) with hδ
  have hδp : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  obtain ⟨η₁, hη₁, hCh⟩ := hCh δ hδp ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)
  set R := max R₀ (j + 10) with hR
  obtain ⟨θ, hθ, hE⟩ := hE δ hδp ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _) R
    (le_max_left _ _)
  obtain ⟨η₂, hη₂, hS⟩ := (@Fact.out ExistsComparisonPathOfQuantitativeControl _) K₀ K C₀ C hK₀ hK hK₀K hC₀ hOne hC
  have hR10 : 10 ≤ R := le_trans (by linarith) (le_max_right R₀ (j + 10))
  obtain ⟨X, _, _, _, _, _, _, _, _, hh, 𝒜, B, S, Ω, hstar, hfam, ⟨ζ, W', ε, v, l, hadm, hε, hl, hl1, hsm, hloop⟩, hTP⟩ :=
    hG R (min η₁ η₂) θ hR10 (lt_min hη₁ hη₂) hθ
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hh, fun hd => ?_⟩
  have hconn : ConnectedSpace X := by
    obtain ⟨φ⟩ := hd
    have : ConnectedSpace UnitFourSphere := by
      refine isConnected_iff_connectedSpace.mp (isConnected_sphere ?_ _ zero_le_one)
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast
    exact φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.toHomeomorph.continuous
  have hok := hadm.qualitative
  have hcm := @Fact.out ExistsConformalCompatibleMetric _
  obtain ⟨M', hM', -⟩ := (hcm (S 0).metric (@Fact.out BifundamentalDoubletFirstRepIsQuaternionicUnitary _)).1
    (fun p => Real.exp ((S 0).conformalFactor p / 2))
    (Real.contDiff_exp.contMDiff.comp (hok.contMDiff_conformalFactor.div_const 2)) (fun p => Real.exp_pos _)
  have hconf : (S 0).metric.IsConformalRescaling M' (S 0).conformalFactor := fun a x _ => by rw [hM' a]; rfl
  have hfam1 : ControlledStructureFamily S Ω C R η₁ := by
    refine ⟨hfam.isSmoothStructureFamily, hfam.hasCocycleDefectIn_diag, hfam.exists_depth_nonneg, hfam.qualitative, ?_, fun s hs => ?_⟩
    · obtain ⟨ζ, W, ε, v, h1, h2, h3, h4, h5⟩ := hfam.exists_quantitativeControl_univ_zero
      exact ⟨ζ, W, ε, v, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h1.le), h5⟩
    · obtain ⟨ζ, W, ε, v, h1, h2, h3, h4, h5⟩ := hfam.exists_quantitativeControl_sublevel s hs
      exact ⟨ζ, W, ε, v, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h1.le), h5⟩
  obtain ⟨l₀, hCh⟩ := hCh X 𝒜 B hconn S Ω R M' (le_max_right _ _) hfam1 hconf
  obtain ⟨l₁, hE⟩ := hE X hd 𝒜 B (S 1) Ω (hfam.qualitative 1) hfam.hasCocycleDefectIn_diag hTP
  obtain ⟨k, m, hm, hdm, hdk⟩ := hCh (max l₀ l₁) (le_max_left _ _)
  have hk := hE _ (le_max_right _ _) k hdk
  obtain ⟨-, -, -, -, -, -, -, -, -, hvol⟩ := hfam.exists_quantitativeControl_univ_zero
  obtain ⟨B₂, M₂, c₁, c₂, hsand, hc⟩ := hS (S 0) M' hstar hadm hfam.hasCocycleDefectIn_diag hε hvol hl hl1
    (hsm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le)) hloop hconf
  refine ⟨𝒜, B, B₂, fun _ => M', M₂, c₁, c₂, hsand, m, ?_, by rw [hc]; exact hdm⟩
  rcases hm with rfl | rfl
  · exact hk
  · exact neg_ne_zero.mpr hk

instance instFactTwoOutOfThreeProperty
    [Fact ExistsOrbitTubularNeighborhood] [Fact DegreeEqBoostedPinnedDegree] [Fact ExistsComparisonPathOfQuantitativeControl] [Fact ExistsSignApproximationEnlargement] [Fact ExistsConformalCompatibleMetric] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    Fact ReductionToGeometryAndDegree := ⟨reductionToGeometryAndDegree⟩

end MonopoleEquations
