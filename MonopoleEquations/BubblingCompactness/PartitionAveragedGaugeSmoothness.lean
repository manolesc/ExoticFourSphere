import MonopoleEquations.BubblingCompactness.PartitionAveragedGaugeIntertwining
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PartitionAveragedGauge

variable {r s : ℕ}

theorem exists_open_eventually_isSmoothUnitaryOn_of_isCompact {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U K : Set RealFourSpace}
    (h : EventuallyUnitaryLocally l f U) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ G, IsOpen G ∧ K ⊆ G ∧ ∀ᶠ n in l, IsSmoothUnitaryOn (f n) G := by
  classical
  have h' : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in l, IsSmoothUnitaryOn (f n) (ball x ρ) := h
  choose! ρ hρ hev using h'
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x (hKU hx)))
  refine ⟨⋃ x ∈ t, ball x (ρ x), isOpen_biUnion fun _ _ => isOpen_ball, hcov, ?_⟩
  have hall := (Filter.eventually_all_finset t).2 fun x hx => hev x (hKU (htK x hx))
  filter_upwards [hall] with n hn
  refine ⟨contDiffOn_of_locally_contDiffOn fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    exact ⟨ball x (ρ x), isOpen_ball, hyx, (hn x hx).contDiffOn.mono inter_subset_right⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    exact (hn x hx).mem_unitary y hyx

theorem mul_mul_mul_star_mem_unitaryThickening [Fact FactorwiseNormalizeIsSmoothRetraction] {T H h k : GaugeAmbientAlgebra r s} (hT : T ∈ unitary (GaugeAmbientAlgebra r s))
    (hh : h ∈ unitary (GaugeAmbientAlgebra r s)) (hk : k ∈ unitary (GaugeAmbientAlgebra r s)) (hH : dist 1 H < 1) :
    T * H * h * star k ∈ GaugeAmbientAlgebra.unitaryThickening r s 1 := by
  obtain ⟨-, hN1, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  refine ⟨T * h * star k, mul_mem (mul_mem hT hh) (Unitary.star_mem hk), ?_⟩
  have e : T * H * h * star k - T * h * star k = T * (H - 1) * h * star k := by
    simp only [mul_sub, sub_mul, mul_one]
  rw [e, (hN1 _ (Unitary.star_mem hk)).2.2 _ |>.2, (hN1 _ hh).2.2 _ |>.2, (hN1 _ hT).2.2 _ |>.1,
    ← dist_eq_norm, dist_comm]
  exact hH

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {χ : Fin 𝒜.numCharts → X → ℝ} {B' Bn : LiftedPrincipalBundle P 𝒜} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem contDiffOn_partitionAveragedGauge (hA : 𝒜.IsAdmissible) (hχ : 𝒜.IsPartitionOfUnity χ) {Ω : Set X} {G : Fin 𝒜.numCharts → Set RealFourSpace}
    (hG : ∀ o, IsOpen (G o)) (hCG : ∀ o, 𝒜.chart o '' (closure Ω ∩ tsupport (χ o)) ⊆ G o)
    (hg : ∀ o, ContDiffOn ℝ ∞ (g o) (G o)) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (partitionAveragedGauge χ B' Bn g a) (𝒜.chartTargetOver Ω a) := by
  unfold partitionAveragedGauge
  refine ContDiffOn.sum fun o _ => ?_
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  by_cases hp : (𝒜.chart a).symm x ∈ tsupport (χ o)
  · have ho : x ∈ 𝒜.overlap a o := ⟨hx.1, hχ.tsupport_subset o hp⟩
    have hyG : 𝒜.transition a o x ∈ G o := hCG o ⟨_, ⟨subset_closure hx.2, hp⟩, rfl⟩
    have hNo : IsOpen (𝒜.overlap a o ∩ 𝒜.transition a o ⁻¹' G o) :=
      (hA.contDiffOn_transition a o).continuousOn.isOpen_inter_preimage (hA.isOpen_overlap a o) (hG o)
    refine ⟨_, hNo, ⟨ho, hyG⟩, ?_⟩
    have hNov : 𝒜.chartTargetOver Ω a ∩ (𝒜.overlap a o ∩ 𝒜.transition a o ⁻¹' G o) ⊆ 𝒜.overlap a o := fun y hy => hy.2.1
    have hχs : ContDiffOn ℝ ∞ (fun y => χ o ((𝒜.chart a).symm y)) (𝒜.chartTarget a) :=
      hA.isSmooth_localize (hχ.contMDiff o) a
    have h1 : ContDiffOn ℝ ∞ (fun y => SpinGaugeMonoid.gaugePart (B'.liftedTransition a o) y)
        (𝒜.chartTargetOver Ω a ∩ (𝒜.overlap a o ∩ 𝒜.transition a o ⁻¹' G o)) := ((B'.contDiffOn_liftedTransition a o).snd.snd).mono hNov
    have h2 : ContDiffOn ℝ ∞ (fun y => g o (𝒜.transition a o y))
        (𝒜.chartTargetOver Ω a ∩ (𝒜.overlap a o ∩ 𝒜.transition a o ⁻¹' G o)) :=
      (hg o).comp ((hA.contDiffOn_transition a o).mono hNov) fun y hy => hy.2.2
    have h3 : ContDiffOn ℝ ∞ (fun y => star (SpinGaugeMonoid.gaugePart (Bn.liftedTransition a o) y))
        (𝒜.chartTargetOver Ω a ∩ (𝒜.overlap a o ∩ 𝒜.transition a o ⁻¹' G o)) :=
      (starCLM r s).contDiff.comp_contDiffOn (((Bn.contDiffOn_liftedTransition a o).snd.snd).mono hNov)
    exact (hχs.mono fun y hy => hy.1.1).smul ((h1.mul h2).mul h3)
  · refine ⟨_, hA.isOpen_chartImage _ (isClosed_tsupport _).isOpen_compl a, ⟨hx.1, hp⟩, ?_⟩
    refine (contDiffOn_const (c := (0 : GaugeAmbientAlgebra r s))).congr fun y hy => ?_
    simp [image_eq_zero_of_notMem_tsupport hy.2.2]

variable {ι : Type} {l : Ultrafilter ι} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_partitionAveragedAdjointGauge (hA : 𝒜.IsAdmissible) (hχ : 𝒜.IsPartitionOfUnity χ) {S : Set X} (hSo : IsOpen Sᶜ) {Bn : ι → LiftedPrincipalBundle P 𝒜}
    {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hT : TendstoTransitionAfterGauge (l : Filter ι) Bn B' S g) (a : Fin 𝒜.numCharts) :
    TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver Sᶜ a) (fun n => partitionAveragedAdjointGauge χ B' (Bn n) (g n) a) (fun _ => 1) := by
  have hUo : IsOpen (𝒜.chartTargetOver Sᶜ a) := hA.isOpen_chartImage _ hSo a
  have TU : ∀ o, ∀ y ∈ 𝒜.overlap a o, SpinGaugeMonoid.gaugePart (B'.liftedTransition a o) y ∈ unitary (GaugeAmbientAlgebra r s) := fun o y hy =>
    gaugePart_mem_unitary (B'.liftedTransition_mem_unitary a o y hy)
  refine (tendstoSmoothLocally_congr_limit (TendstoSmoothLocally.sum Finset.univ
    (g := fun o x => χ o ((𝒜.chart a).symm x) • (1 : GaugeAmbientAlgebra r s)) hUo fun o _ => ?_)
    (fun x _ => by simp only [← Finset.sum_smul, hχ.sum_eq_one, one_smul])).congr_of_forall_eq
    (fun _ _ => rfl) (fun _ => rfl)
  refine tendstoSmoothLocally_cutoff_smul (O := 𝒜.overlap a o) (Z := 𝒜.chartTargetOver (tsupport (χ o))ᶜ a) hUo
    (hA.isOpen_chartImage _ (isClosed_tsupport _).isOpen_compl a)
    ((hA.isSmooth_localize (hχ.contMDiff o) a).mono fun y hy => hy.1)
    (fun y hy => image_eq_zero_of_notMem_tsupport hy.2) (fun y hy => ?_) ?_
  · by_cases h : (𝒜.chart a).symm y ∈ tsupport (χ o)
    · exact Or.inl ⟨hy.1, hχ.tsupport_subset o h⟩
    · exact Or.inr ⟨hy.1, h⟩
  · have h1 := hT a o
    refine tendstoSmoothLocally_congr_limit ((tendstoSmoothLocally_const h1.isOpen h1.contDiffOn).bilinear
      (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) (h1.continuousLinearMap (starCLM r s))) fun y hy => ?_
    exact (Unitary.mul_star_self_of_mem (TU o y hy.1)).symm
end

end PartitionAveragedGauge
end MonopoleEquations
