import MonopoleEquations.BubblingCompactness.LocalLimitGaugeAction
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X)

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem chartTargetOver_compl (S : Set X) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver Sᶜ a = 𝒜.chartTarget a \ 𝒜.chartTargetOver S a := by
  ext x; simp only [FiniteAtlas.chartTargetOver, mem_inter_iff, mem_preimage, mem_compl_iff, mem_diff]; tauto

theorem chartTargetOver_subset (S : Set X) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver S a ⊆ 𝒜.chartTarget a := inter_subset_left

theorem finite_chartTargetOver {S : Set X} (hS : S.Finite) (a : Fin 𝒜.numCharts) : (𝒜.chartTargetOver S a).Finite := by
  refine (hS.image (𝒜.chart a)).subset fun x hx => ⟨(𝒜.chart a).symm x, hx.2, (𝒜.chart a).right_inv hx.1⟩

theorem chart_mem_chartTargetOver {S : Set X} {p : X} (hp : p ∈ S) {a : Fin 𝒜.numCharts} (ha : p ∈ (𝒜.chart a).source) :
    𝒜.chart a p ∈ 𝒜.chartTargetOver S a := ⟨(𝒜.chart a).map_source ha, by simpa [(𝒜.chart a).left_inv ha] using hp⟩

theorem isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target (𝒜.chart b).open_source

theorem overlap_subset_chartTarget (a b : Fin 𝒜.numCharts) : 𝒜.overlap a b ⊆ 𝒜.chartTarget a := inter_subset_left

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem transition_mem_chartTargetOver_compl {S : Set X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (hS : x ∈ 𝒜.chartTargetOver Sᶜ a) :
    𝒜.transition a b x ∈ 𝒜.chartTargetOver Sᶜ b := by
  refine ⟨transition_mem_chartTarget 𝒜 hx, ?_⟩
  show (𝒜.chart b).symm (𝒜.chart b ((𝒜.chart a).symm x)) ∈ Sᶜ
  rw [(𝒜.chart b).left_inv hx.2]; exact hS.2

theorem overlap_subset_closure_inter_chartTargetOver_compl {S : Set X} (hS : S.Finite) (a b : Fin 𝒜.numCharts) :
    𝒜.overlap a b ⊆ closure (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a) := by
  have hd : Dense ((univ : Set RealFourSpace) \ 𝒜.chartTargetOver S a) := dense_univ.diff_finite (finite_chartTargetOver 𝒜 hS a)
  refine (hd.open_subset_closure_inter (isOpen_overlap 𝒜 a b)).trans (closure_mono ?_)
  rintro x ⟨hx, -, hx'⟩
  exact ⟨hx, by rw [chartTargetOver_compl]; exact ⟨overlap_subset_chartTarget 𝒜 a b hx, hx'⟩⟩

end

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {l : Ultrafilter ι} {U : Set RealFourSpace}

theorem tendstoSmoothLocally_congr [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g g' : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) (hg : ∀ x ∈ U, g x = g' x) : TendstoSmoothLocally (l : Filter ι) U f g' :=
  SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto h.isOpen (SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally h) fun x hx => by
    rw [← hg x hx]; exact SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally h x hx

theorem tendstoSmoothLocally_unique {f : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (h' : TendstoSmoothLocally (l : Filter ι) U f g') {x : RealFourSpace} (hx : x ∈ U) : g x = g' x :=
  tendsto_nhds_unique (h.tendsto hx) (h'.tendsto hx)

end

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U')
    (hs : U' ⊆ U) : e.IsSmoothOn U' :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {ι : Type} {l : Ultrafilter ι}

theorem tendstoSmoothLocally_frame_of_tendsto [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] (M : ℝ → CompatibleMetric B) (hM : CompatibleMetric.IsSmoothFamily M)
    (tn : ι → ℝ) (t' : ℝ) (ht : Tendsto tn (l : Filter ι) (𝓝 t')) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => (M (tn n)).frame a) ((M t').frame a) :=
  OffFiniteEquivalenceConvergence.tendstoSmoothLocally_comp_tendsto (isOpen_chartTarget 𝒜 a) (fun z : ℝ × RealFourSpace => (M z.1).frame a z.2) (hM a) tn t' ht

end

end LocalConfigurationLimit
end MonopoleEquations
