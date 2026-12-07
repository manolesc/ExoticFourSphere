import MonopoleEquations.APrioriEstimates.InterpolatedConformalFactor
import MonopoleEquations.APrioriEstimates.APrioriHypotheses
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ConformalDegreeInvariance

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem hasEquationDegree_congr {M M' : CompatibleMetric B} {c : GaugeFactor r s → ℝ} {N N' : 𝒜.LocalFamily (V → EquationFibre r s V)}
    {O O' : Set (Configuration 𝒜 r s V)} {k : ℤ} (h : HasEquationDegree M c N O k) (he : 𝒜.EqOnTargets M.frame M'.frame)
    (hN : 𝒜.EqOnTargets N N') (hO : ∀ c', c' ∈ O ↔ c' ∈ O') : HasEquationDegree M' c N' O' k := by
  obtain ⟨𝒟, J, ℛ, N₁, O₁, t, ht, hPt, hDom, heq, hc, hη, hN1, hO1, hdeg⟩ := h
  exact ⟨𝒟, J, ℛ, N₁, O₁, t, ht, hPt, hDom, fun a x hx => (heq a hx).trans (he a hx), hc, hη,
    fun a x hx => (hN1 a hx).trans (hN a hx),
    fun u => (hO1 u).trans (exists_congr fun c' => and_congr (hO c') Iff.rfl), hdeg⟩

theorem hasEquationDegree_univ_of_isSmoothConfiguration [Fact GeometricSystemCorrespondence] (hP : P.IsQuaternionicUnitary) {M M' : CompatibleMetric B} {c : GaugeFactor r s → ℝ}
    {N N' : 𝒜.LocalFamily (V → EquationFibre r s V)} {k : ℤ} (h : HasEquationDegree M c N {z | M.IsSmoothConfiguration z} k)
    (he : 𝒜.EqOnTargets M.frame M'.frame) (hN : 𝒜.EqOnTargets N N') : HasEquationDegree M' c N' univ k := by
  obtain ⟨𝒟, J, ℛ, N₁, O₁, t, ht, hPt, hDom, heq, hc, hη, hN1, hO1, hdeg⟩ := h
  refine ⟨𝒟, J, ℛ, N₁, O₁, t, ht, hPt, hDom, fun a x hx => (heq a hx).trans (he a hx), hc, hη,
    fun a x hx => (hN1 a hx).trans (hN a hx), fun u => (hO1 u).trans ⟨?_, ?_⟩, hdeg⟩
  · rintro ⟨c', -, h⟩
    exact ⟨c', mem_univ _, h⟩
  · rintro -
    have hcfg : (𝒟.metric t).IsSmoothConfiguration (𝒟.configuration t u.1) :=
      ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t).1 u
    exact ⟨𝒟.configuration t u.1, isSmoothConfiguration_of_eqOnTargets heq hcfg, fun a x _ => rfl, fun a x _ => rfl⟩
end

end ConformalDegreeInvariance

open ConformalDegreeInvariance in
theorem degreeInvariantUnderConformalChange [Fact VariableCouplingIdentities] [Fact ExistsConformalCompatibleMetric] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact PinnedPerturbationAdmissible]
    [Fact EquationDegreeHomotopyInvariant] [Fact VirtualDimensionFormulas] [Fact BifundamentalRepsPreserveOrientation] [Fact GeometricSystemCorrespondence] : DegreeInvariantUnderConformalChange := by
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω M' hok hconf hcpt k hk
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := @Fact.out BifundamentalDoubletFirstRepIsQuaternionicUnitary _
  have hf := hok.contMDiff_conformalFactor
  have hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × X => (z.1, S.conformalFactor z.2)) :=
    contMDiff_fst.prodMk_space (hf.comp contMDiff_snd)
  obtain ⟨Mp, hMp, hMpe⟩ := ((@Fact.out ExistsConformalCompatibleMetric _) S.metric hV).2
    (fun z : ℝ × X => Real.exp (z.1 * S.conformalFactor z.2 / 2))
    ((by fun_prop : ContDiff ℝ ∞ fun w : ℝ × ℝ => Real.exp (w.1 * w.2 / 2)).comp_contMDiff hj)
    (fun _ => Real.exp_pos _)
  have hMpe' : ∀ τ a, (Mp τ).frame a = (S.metric.frame a).conformalRescale (𝒜.localize (interpolatedConformalFactor S τ) a) := fun τ a => hMpe τ a
  have hpath : IsSmoothStructureFamily (interpolatedStructureData S Mp) :=
    ⟨hMp, (by fun_prop : ContDiff ℝ ∞ fun w : ℝ × ℝ => (1 - w.1) * w.2).comp_contMDiff hj,
      hok.contMDiff_cutoff.comp contMDiff_snd, hok.contMDiff_depth.comp contMDiff_snd⟩
  have hok' : ∀ s, (interpolatedStructureData S Mp s).Admissible Ω := fun s =>
    ⟨hok.isOpen, hok.hasDiagonalTransitions, hok.normalizesImagIOn, contMDiff_interpolatedStructureData_conformalFactor Mp hf s, hok.contMDiff_cutoff, hok.contMDiff_depth, hok.cutoff_mem_Icc, hok.tsupport_cutoff_subset, hok.cutoff_eq_one_of_neg_one_le_depth⟩
  obtain ⟨hPt, -, -, hDom, -⟩ := (@Fact.out PinnedPerturbationAdmissible _) δ₀ n hT X 𝒜 B (interpolatedStructureData S Mp) Ω (fun _ => 0)
    (fun _ _ => 1) hpath hok' contDiff_const contMDiff_const (fun _ _ h => (h rfl).elim)
  have hcan : ∀ i : Fin 2, B.IsPositiveSpinFactor i := fun i a b x hx => by
    rw [hok.hasDiagonalTransitions a b x hx]
    fin_cases i <;> simp [diagonalGaugeElement]
  have htriv : B.CircleFactorsTrivial := fun a b x hx => by
    rw [hok.hasDiagonalTransitions a b x hx]
    simp [diagonalGaugeElement]
  have hind : B.deformationPair.index (Mp 0).frameGeometry = 0 := ((@Fact.out VirtualDimensionFormulas _) X 𝒜).2.1 B (Mp 0) (hcan 0) (hcan 1) htriv
  have h0e : (Mp 0).frame = S.metric.frame := funext fun a => by
    rw [hMpe']
    funext x
    simp [Frame.conformalRescale, interpolatedConformalFactor, FiniteAtlas.localize]
  have h0f : (fun p => (1 - (0 : ℝ)) * S.conformalFactor p) = S.conformalFactor := funext fun p => by simp
  have hk0 : HasEquationDegree (Mp 0) firstRepCouplings ((interpolatedStructureData S Mp 0).pinnedPerturbation n 0 fun _ => 1)
      {z | (0, z) ∈ {z : ℝ × Configuration 𝒜 2 2 RepresentationSpace | (interpolatedStructureData S Mp z.1).metric.IsSmoothConfiguration z.2}} k := by
    refine hasEquationDegree_congr hk (fun a x _ => by rw [h0e]) (fun a x _ => ?_) (fun c' => ?_)
    · show equationRhs n (S.metric.frame a) (𝒜.localize S.conformalFactor a) _ _ x =
        equationRhs n ((Mp 0).frame a) (𝒜.localize (fun p => (1 - (0 : ℝ)) * S.conformalFactor p) a) _ _ x
      rw [h0e, h0f]
      rfl
    · exact ⟨isSmoothConfiguration_of_eqOnTargets (fun a x _ => show S.metric.frame a x = (Mp 0).frame a x by rw [h0e]),
        isSmoothConfiguration_of_eqOnTargets (fun a x _ => show (Mp 0).frame a x = S.metric.frame a x by rw [h0e])⟩
  obtain ⟨m, hm, hgd⟩ := (@Fact.out EquationDegreeHomotopyInvariant _) X 𝒜 2 2 RepresentationSpace bifundamentalDoubletFirstRep hV B (@Fact.out BifundamentalRepsPreserveOrientation _).2.1
    (fun s => (interpolatedStructureData S Mp s).metric) (fun _ => firstRepCouplings) (fun s => (interpolatedStructureData S Mp s).pinnedPerturbation n 0 fun _ => 1)
    {z | (interpolatedStructureData S Mp z.1).metric.IsSmoothConfiguration z.2} hMp contDiff_const hind hPt hDom (isCompactModuliFamily_interpolatedStructureData n hf hMpe' hcpt) k hk0
  refine ⟨m, hm, hasEquationDegree_univ_of_isSmoothConfiguration hV hgd (fun a x hx => ?_) (fun a x _ => ?_)⟩
  · show (Mp 1).frame a x = M'.frame a x
    rw [hMpe', hconf a x hx]
    simp [Frame.conformalRescale, interpolatedConformalFactor, FiniteAtlas.localize]
  · funext v
    show equationRhs n ((Mp 1).frame a) (𝒜.localize (fun p => (1 - (1 : ℝ)) * S.conformalFactor p) a) _ _ x v = 0
    rw [show (fun p => (1 - (1 : ℝ)) * S.conformalFactor p) = fun _ => 0 from funext fun p => by simp]
    simp [equationRhs, curvatureEquationRhs, chiralEquationRhs, Frame.directionalDeriv, FiniteAtlas.localize]
    refine ⟨rfl, ?_⟩
    simp [Function.comp_def]

instance instFactDegreeInvariantUnderConformalChange
    [Fact VariableCouplingIdentities] [Fact ExistsConformalCompatibleMetric] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact PinnedPerturbationAdmissible]
    [Fact EquationDegreeHomotopyInvariant] [Fact VirtualDimensionFormulas] [Fact BifundamentalRepsPreserveOrientation] [Fact GeometricSystemCorrespondence] : Fact DegreeInvariantUnderConformalChange := ⟨degreeInvariantUnderConformalChange⟩

end MonopoleEquations
