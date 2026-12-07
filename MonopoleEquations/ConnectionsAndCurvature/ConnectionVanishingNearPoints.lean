import MonopoleEquations.ConnectionsAndCurvature.TopologicalChargeStatements
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

namespace SmoothSectionExtension

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem exists_pos_radius_chartBalls_disjoint [T2Space X] (𝒜 : FiniteAtlas X) (S : Finset X) : ∃ ρ : ℝ, 0 < ρ ∧
    (∀ p ∈ S, Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (3 * ρ) ⊆ 𝒜.chartTarget (𝒜.chartIndex p)) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint
      ((𝒜.chart (𝒜.chartIndex p)).symm '' Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (3 * ρ))
      ((𝒜.chart (𝒜.chartIndex q)).symm '' Metric.closedBall (𝒜.chart (𝒜.chartIndex q) q) (3 * ρ)) := by
  obtain ⟨O, hO, hdisj⟩ := (S.finite_toSet).t2_separation
  have hε : ∀ p : X, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (𝒜.chart (𝒜.chartIndex p) p) ε ⊆
      (𝒜.chart (𝒜.chartIndex p)).target ∩ (𝒜.chart (𝒜.chartIndex p)).symm ⁻¹' O p := by
    intro p
    have hsrc : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
    have hopen : IsOpen ((𝒜.chart (𝒜.chartIndex p)).target ∩ (𝒜.chart (𝒜.chartIndex p)).symm ⁻¹' O p) :=
      (𝒜.chart (𝒜.chartIndex p)).continuousOn_symm.isOpen_inter_preimage (𝒜.chart (𝒜.chartIndex p)).open_target (hO p).2
    have hmem : 𝒜.chart (𝒜.chartIndex p) p ∈ (𝒜.chart (𝒜.chartIndex p)).target ∩ (𝒜.chart (𝒜.chartIndex p)).symm ⁻¹' O p := by
      refine ⟨(𝒜.chart (𝒜.chartIndex p)).map_source hsrc, ?_⟩
      show (𝒜.chart (𝒜.chartIndex p)).symm (𝒜.chart (𝒜.chartIndex p) p) ∈ O p
      rw [(𝒜.chart (𝒜.chartIndex p)).left_inv hsrc]; exact (hO p).1
    exact Metric.isOpen_iff.1 hopen _ hmem
  choose ε hε0 hεb using hε
  set T : Finset ℝ := insert 1 (S.image ε) with hT
  have hTne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set δ := T.min' hTne with hδ
  have hδpos : 0 < δ := by
    have hm := T.min'_mem hTne
    rw [← hδ, hT, Finset.mem_insert, Finset.mem_image] at hm
    rcases hm with h | ⟨p, -, hp⟩
    · rw [h]; exact one_pos
    · rw [← hp]; exact hε0 p
  have hδle : ∀ p ∈ S, δ ≤ ε p := fun p hp =>
    T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε hp))
  have hsub : ∀ p ∈ S, Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (3 * (δ / 4)) ⊆
      (𝒜.chart (𝒜.chartIndex p)).target ∩ (𝒜.chart (𝒜.chartIndex p)).symm ⁻¹' O p := by
    intro p hp
    refine subset_trans (Metric.closedBall_subset_ball ?_) (hεb p)
    have := hδle p hp
    linarith
  refine ⟨δ / 4, by positivity, fun p hp => fun y hy => (hsub p hp hy).1, ?_⟩
  intro p hp q hq hpq
  have himg : ∀ p ∈ S, (𝒜.chart (𝒜.chartIndex p)).symm '' Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (3 * (δ / 4)) ⊆
      O p := by
    rintro p hp _ ⟨y, hy, rfl⟩
    exact (hsub p hp hy).2
  exact (hdisj (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) hpq).mono (himg p hp) (himg q hq)

end SmoothSectionExtension
end MonopoleEquations

namespace MonopoleEquations
namespace SmoothSectionExtension

theorem exists_isSmoothSection_eq_on_closedBall {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {G : OrthonormalFrameMetric 𝒜}
    {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {κ' : TransitionCocycle 𝒜 W'}
    (hA : TransitionCocycle.SmoothSectionCalculus G κ κ') (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u (𝒜.chartTarget a))
    (c : RealFourSpace) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.closedBall c (3 * ρ) ⊆ 𝒜.chartTarget a) :
    ∃ σ : 𝒜.LocalFamily W, κ.IsSmoothSection σ ∧ (∀ x ∈ Metric.closedBall c (2 * ρ), σ a x = u x) ∧
      ∀ b, ∀ x ∈ 𝒜.chartTarget b, (𝒜.chart b).symm x ∉ (𝒜.chart a).symm '' Metric.closedBall c (3 * ρ) → σ b x = 0 := by
  let f : ContDiffBump c := ⟨2 * ρ, 3 * ρ, by positivity, by linarith⟩
  have hK : IsCompact (Metric.closedBall c (3 * ρ)) := isCompact_closedBall c _
  have hv : ContDiffOn ℝ ∞ (fun x => f x • u x) (𝒜.chartTarget a) :=
    (f.contDiff.contDiffOn).smul hu
  have hz : ∀ x ∈ 𝒜.chartTarget a, x ∉ Metric.closedBall c (3 * ρ) → f x • u x = 0 := by
    intro x _ hx
    have : f.rOut ≤ dist x c := by
      rw [Metric.mem_closedBall, not_le] at hx; exact hx.le
    rw [f.zero_of_le_dist this, zero_smul]
  obtain ⟨σ, hσ, heq, hzero⟩ := hA.exists_isSmoothSection_extend_zero hκ a hv hK hball hz
  refine ⟨σ, hσ, fun x hx => ?_, hzero⟩
  have hx3 : x ∈ Metric.closedBall c (3 * ρ) :=
    Metric.closedBall_subset_closedBall (by linarith) hx
  rw [heq (hball hx3)]
  have : f x = 1 := f.one_of_mem_closedBall hx
  show f x • u x = u x
  rw [this, one_smul]

theorem isSmoothSection_sum {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {G : OrthonormalFrameMetric 𝒜}
    {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {κ' : TransitionCocycle 𝒜 W'}
    (hA : TransitionCocycle.SmoothSectionCalculus G κ κ') {ι : Type} (S : Finset ι) (σ : ι → 𝒜.LocalFamily W)
    (hσ : ∀ p ∈ S, κ.IsSmoothSection (σ p)) : κ.IsSmoothSection fun a x => ∑ p ∈ S, σ p a x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hA.isSmoothSection_zero
  | insert p S hp ih =>
    simp only [Finset.sum_insert hp]
    exact hA.isSmoothSection_add (hσ p (Finset.mem_insert_self _ _))
      (ih fun q hq => hσ q (Finset.mem_insert_of_mem hq))

end SmoothSectionExtension

theorem existsConnectionVanishingNearFinset [Fact ExistsConnection] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] :
    ExistsConnectionVanishingNearFinset := by
  have hBA := @Fact.out HasAssociatedBundleCocycles _
  have hMA := @Fact.out HasSmoothOperations _
  have hCA := @Fact.out HasSmoothSectionCalculus _
  have hPE := @Fact.out ExistsConnection _
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M S hP
  classical
  obtain ⟨A0, hA0⟩ := hPE M hP
  obtain ⟨ρ, hρ, hball, hdisj⟩ := SmoothSectionExtension.exists_pos_radius_chartBalls_disjoint 𝒜 S
  have hCoc := hCA M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) (B.adjointCocycle.cotangentTensor M.frameGeometry)
  have hκ : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsOrthogonalCocycle :=
    (hCA M.frameGeometry B.adjointCocycle B.adjointCocycle).cotangentTensor_isOrthogonalCocycle (hBA (B := B) B.adjointCocycle hP).adjointCocycle_isOrthogonalCocycle
  have hMet := hMA M (fun _ => 0) hP
  have hex : ∀ p, p ∈ S → ∃ σ : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s)), (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection σ ∧
      (∀ x ∈ Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (2 * ρ), σ (𝒜.chartIndex p) x = A0 (𝒜.chartIndex p) x) ∧
      ∀ b, ∀ x ∈ 𝒜.chartTarget b, (𝒜.chart b).symm x ∉
        (𝒜.chart (𝒜.chartIndex p)).symm '' Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (3 * ρ) → σ b x = 0 :=
    fun p hp => SmoothSectionExtension.exists_isSmoothSection_eq_on_closedBall hCoc hκ (𝒜.chartIndex p) (hA0.smooth (𝒜.chartIndex p)) _ hρ (hball p hp)
  choose! σ hσ hσeq hσz using hex
  have hsum := SmoothSectionExtension.isSmoothSection_sum hCoc S σ hσ
  refine ⟨ρ, fun a x => A0 a x + -(∑ p ∈ S, σ p a x), hρ, hMet.isConnection_add_of_isSmoothSection hA0 (hCoc.isSmoothSection_neg hsum), ?_, ?_⟩
  · intro q hq
    have hsub2 : Metric.closedBall (𝒜.chart (𝒜.chartIndex q) q) (2 * ρ) ⊆
        Metric.closedBall (𝒜.chart (𝒜.chartIndex q) q) (3 * ρ) :=
      Metric.closedBall_subset_closedBall (by linarith)
    refine ⟨subset_trans hsub2 (hball q hq), fun x hx => ?_⟩
    have hxU : x ∈ 𝒜.chartTarget (𝒜.chartIndex q) := hball q hq (hsub2 hx)
    show A0 (𝒜.chartIndex q) x + -(∑ p ∈ S, σ p (𝒜.chartIndex q) x) = 0
    rw [Finset.sum_eq_single_of_mem q hq, hσeq q hq x hx, add_neg_cancel]
    intro p hp hpq
    refine hσz p hp _ x hxU ?_
    intro hmem
    have hmem' : (𝒜.chart (𝒜.chartIndex q)).symm x ∈
        (𝒜.chart (𝒜.chartIndex q)).symm '' Metric.closedBall (𝒜.chart (𝒜.chartIndex q) q) (3 * ρ) :=
      ⟨x, hsub2 hx, rfl⟩
    exact Set.disjoint_left.1 (hdisj p hp q hq hpq) hmem hmem'
  · intro p hp q hq hpq
    have hsub2 : ∀ p : X, Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (2 * ρ) ⊆
        Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (3 * ρ) := fun _ =>
      Metric.closedBall_subset_closedBall (by linarith)
    exact (hdisj p hp q hq hpq).mono (Set.image_mono (hsub2 p)) (Set.image_mono (hsub2 q))

instance instFactGaugePotentialFlatNearPoint
    [Fact ExistsConnection] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] : Fact ExistsConnectionVanishingNearFinset :=
  ⟨existsConnectionVanishingNearFinset⟩

end MonopoleEquations
