import MonopoleEquations.BubbleTreeModels.FieldStrengthConvergence
import MonopoleEquations.BubbleTreeModels.WeightDensityContinuity
import MonopoleEquations.BubbleTreeModels.LocalDistControlConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DensityAtomFamilyConvergence
open BubbleTreeContinuity MomentDistControlledDependence

theorem exists_pos_forall_of_finite_of_antitone {J : Type} [Finite J] {P : J → ℝ → Prop} (hm : ∀ j a b, 0 < a → a ≤ b → P j b → P j a)
    (h : ∀ j, ∃ a > 0, P j a) : ∃ a > 0, ∀ j, P j a := by
  choose a ha hP using h
  cases isEmpty_or_nonempty J
  · exact ⟨1, one_pos, fun j => (IsEmpty.false j).elim⟩
  · obtain ⟨j0, hj0⟩ := Finite.exists_min a
    exact ⟨a j0, ha j0, fun j => hm j _ _ (ha j0) (hj0 j) (hP j)⟩

theorem exists_forall_of_finite_of_monotone {J : Type} [Finite J] {P : J → ℝ → Prop} (hm : ∀ j a b, a ≤ b → P j a → P j b)
    (h : ∀ j, ∃ a, P j a) : ∃ a, ∀ j, P j a := by
  choose a hP using h
  cases isEmpty_or_nonempty J
  · exact ⟨0, fun j => (IsEmpty.false j).elim⟩
  · obtain ⟨j0, hj0⟩ := Finite.exists_max a
    exact ⟨a j0, fun j => hm j _ _ (hj0 j) (hP j)⟩

theorem frame_tendsto_of_tendsto_time {ι : Type} {O : Set RealFourSpace} (hO : IsOpen O) {e : ℝ → Frame}
    (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ O))
    (hinv : ∀ t, ∀ u ∈ O, (e t u).IsInvertible) {l : Filter ι} {t : ι → ℝ} {t0 : ℝ}
    (ht : Tendsto t l (𝓝 t0)) {u0 : RealFourSpace} (hu0 : u0 ∈ O) :
    Tendsto (fun z : ι × RealFourSpace => e (t z.1) z.2) (l ×ˢ 𝓝 u0) (𝓝 (e t0 u0)) ∧
    (∀ i, Tendsto (fun z : ι × RealFourSpace => (e (t z.1)).basisVector i z.2) (l ×ˢ 𝓝 u0) (𝓝 ((e t0).basisVector i u0))) ∧
    (∀ i j k, Tendsto (fun z : ι × RealFourSpace => (e (t z.1)).structureCoeff i j k z.2) (l ×ˢ 𝓝 u0) (𝓝 ((e t0).structureCoeff i j k u0))) ∧
    Tendsto (fun z : ι × RealFourSpace => (e (t z.1)).volumeDensity z.2) (l ×ˢ 𝓝 u0) (𝓝 ((e t0).volumeDensity u0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := frame_continuousAt_of_contDiffOn hO he hinv (t0 := t0) hu0
  have hp : Tendsto (fun z : ι × RealFourSpace => (t z.1, z.2)) (l ×ˢ 𝓝 u0) (𝓝 (t0, u0)) :=
    (ht.comp tendsto_fst).prodMk_nhds tendsto_snd
  exact ⟨h1.tendsto.comp hp, fun i => (h2 i).tendsto.comp hp, fun i j k => (h3 i j k).tendsto.comp hp,
    h4.tendsto.comp hp⟩

theorem tendsto_frame_flat_prod_nhds {ι : Type} {l : Filter ι} (u0 : RealFourSpace) :
    (∀ i, Tendsto (fun z : ι × RealFourSpace => Frame.flat.basisVector i z.2) (l ×ˢ 𝓝 u0) (𝓝 (Frame.flat.basisVector i u0))) ∧
    (∀ i j k, Tendsto (fun z : ι × RealFourSpace => Frame.flat.structureCoeff i j k z.2) (l ×ˢ 𝓝 u0) (𝓝 (Frame.flat.structureCoeff i j k u0))) := by
  have he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (fun _ : ℝ => Frame.flat) z.1 z.2) (univ ×ˢ univ) :=
    contDiffOn_const
  obtain ⟨-, h2, h3, -⟩ := frame_tendsto_of_tendsto_time isOpen_univ he (fun _ _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩)
    (l := l) (t := fun _ => (0 : ℝ)) tendsto_const_nhds (mem_univ u0)
  exact ⟨h2, h3⟩

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k d n : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
  {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
  {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
  {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}

theorem tendsto_time_and_attachment_and_energy (hL : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv) {x0 : StandardInnerSpace d} (hx0 : x0 ∈ D) :
    Tendsto (fun x => (z x).time) (𝓝[D] x0) (𝓝 (z x0).time) ∧
    (∀ c, Tendsto (fun x => att x c) (𝓝[D] x0) (𝓝 (att x0 c))) ∧
    ∀ v, Tendsto (fun x => (vx x v).energy) (𝓝[D] x0) (𝓝 (vx x0 v).energy) := by
  obtain ⟨Cl, hCl⟩ := hL.exists_dist_le_mul_dist_finiteData
  have hF := (hCl.continuousOn x0 hx0).tendsto
  refine ⟨(continuous_fst.tendsto _).comp hF, fun c => ?_, fun v => ?_⟩
  · exact ((continuous_apply c).tendsto _).comp (((continuous_fst.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).tendsto _).comp hF)
  · exact ((continuous_apply v).tendsto _).comp (((continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).tendsto _).comp hF)

theorem tendsto_subtreeEnergy_of_tendsto_energy {l : Filter (StandardInnerSpace d)} {x0 : StandardInnerSpace d}
    (hm : ∀ v, Tendsto (fun x => (vx x v).energy) l (𝓝 (vx x0 v).energy)) (c : Fin n) :
    Tendsto (fun x => (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c) l
      (𝓝 ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x0).descendantEnergy c)) := by
  simp only [BubbleTree.descendantEnergy, treeAt]
  refine tendsto_finset_sum _ fun w _ => ?_
  by_cases hw : Relation.ReflTransGen (fun a b => par a = some b) w c
  · simp only [hw, if_true]; exact hm w
  · simp only [hw, if_false]; exact tendsto_const_nhds

end DensityAtomFamilyConvergence
end MonopoleEquations
