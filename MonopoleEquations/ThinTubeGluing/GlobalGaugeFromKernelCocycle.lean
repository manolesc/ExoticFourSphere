import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem ineffectiveKernel_finite_and_central [Fact CoverCoordinateDeckProperties] : ineffectiveKernel.Finite ∧ 1 ∈ ineffectiveKernel ∧ ∀ γ ∈ ineffectiveKernel, star γ ∈ ineffectiveKernel ∧ (∀ g, γ * g = g * γ) ∧
    InfinitesimalGaugeAlgebra.adjointAction γ = 1 ∧ γ * γ = 1 ∧ (∀ γ' ∈ ineffectiveKernel, γ * γ' ∈ ineffectiveKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧ bifundamentalDoubletFirstRep.IsIneffectiveCentral (1, 1, γ) ∧
    (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ ∀ y, equationSymmetryAction (1, 1, γ) y = y :=
  (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem ineffectiveKernel_contains_one [Fact CoverCoordinateDeckProperties] : (1 : GaugeAmbientAlgebra 2 2) ∈ ineffectiveKernel := ineffectiveKernel_finite_and_central.2.1
theorem ineffectiveKernel_star_mem [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : star γ ∈ ineffectiveKernel := (ineffectiveKernel_finite_and_central.2.2 γ h).1
theorem ineffectiveKernel_mul_mem [Fact CoverCoordinateDeckProperties] {γ γ' : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (h' : γ' ∈ ineffectiveKernel) : γ * γ' ∈ ineffectiveKernel :=
  ((ineffectiveKernel_finite_and_central.2.2 γ h).2.2.2.2.1 γ' h').1
theorem ineffectiveKernel_eq_of_norm_sub_lt_two [Fact CoverCoordinateDeckProperties] {γ γ' : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (h' : γ' ∈ ineffectiveKernel) (hd : ‖γ - γ'‖ < 2) :
    γ = γ' := ((ineffectiveKernel_finite_and_central.2.2 γ h).2.2.2.2.1 γ' h').2 hd

def IneffectiveKernel : Type := {γ : GaugeAmbientAlgebra 2 2 // γ ∈ ineffectiveKernel}

instance instGroupIneffectiveKernel [Fact CoverCoordinateDeckProperties] : Group IneffectiveKernel where
  mul a b := ⟨a.1 * b.1, ineffectiveKernel_mul_mem a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, ineffectiveKernel_contains_one⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv a := ⟨star a.1, ineffectiveKernel_star_mem a.2⟩
  inv_mul_cancel a := Subtype.ext (Unitary.star_mul_self_of_mem a.2.1)

def ineffectiveKernelMk (γ : GaugeAmbientAlgebra 2 2) (h : γ ∈ ineffectiveKernel) : IneffectiveKernel := ⟨γ, h⟩

theorem ineffectiveKernel_mul_val [Fact CoverCoordinateDeckProperties] (a b : IneffectiveKernel) : (a * b).1 = a.1 * b.1 := rfl

theorem isOpen_tube_of_coveringHypothesis [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) :=
  ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1

theorem simplyConnectedSpace_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} (hne : (tube ρ).Nonempty) : SimplyConnectedSpace (tube ρ) := by
  have := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).2.contractibleSpace hne
  infer_instance

theorem locallyPathConnectedSpace_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : LocallyPathConnectedSpace (tube ρ) :=
  (isOpen_tube_of_coveringHypothesis ρ).locallyPathConnectedSpace

theorem eventually_eq_of_continuousOn_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {f : RealFourSpace → GaugeAmbientAlgebra 2 2} {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hG : ∀ p ∈ U, f p ∈ ineffectiveKernel) {x : RealFourSpace} (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, f y = f x := by
  have h1 : ∀ᶠ y in 𝓝 x, f y ∈ ball (f x) 2 :=
    (hf.continuousAt (hU.mem_nhds hx)) (ball_mem_nhds _ (by norm_num))
  filter_upwards [h1, hU.mem_nhds hx] with y hy hyU
  rw [mem_ball, dist_eq_norm] at hy
  exact ineffectiveKernel_eq_of_norm_sub_lt_two (hG y hyU) (hG x hx) hy

section
variable {ρ : ℝ} {ι : Type} (V : ι → Set RealFourSpace) (g : ι → RealFourSpace → GaugeAmbientAlgebra 2 2)

def transitionCocycle [Fact CoverCoordinateDeckProperties] (hG : ∀ i j, ∀ x ∈ V i ∩ V j, g i x * star (g j x) ∈ ineffectiveKernel) (i j : ι)
    (p : tube ρ) : IneffectiveKernel := by
  classical
  exact if h : (p : RealFourSpace) ∈ V i ∩ V j then ineffectiveKernelMk (g i p * star (g j p)) (hG i j p h) else 1

theorem cocycle_val_eq_mul_star [Fact CoverCoordinateDeckProperties] (hG : ∀ i j, ∀ x ∈ V i ∩ V j, g i x * star (g j x) ∈ ineffectiveKernel) {i j : ι}
    {p : tube ρ} (h : (p : RealFourSpace) ∈ V i ∩ V j) : (transitionCocycle V g hG i j p).1 = g i p * star (g j p) := by
  unfold transitionCocycle; rw [dif_pos h]; rfl

end

theorem exists_global_gauge_of_transition_mem_ineffectiveKernel [Fact LocallyConstantCocycleIsCoboundary] [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {ι : Type} (V : ι → Set RealFourSpace)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra 2 2) (hV : ∀ i, IsOpen (V i)) (hsub : ∀ i, V i ⊆ tube ρ)
    (hcov : ∀ x ∈ tube ρ, ∃ i, x ∈ V i) (hg : ∀ i, IsSmoothUnitaryOn (g i) (V i))
    (hG : ∀ i j, ∀ x ∈ V i ∩ V j, g i x * star (g j x) ∈ ineffectiveKernel) :
    ∃ M : RealFourSpace → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryOn M (tube ρ) ∧ ∀ i, ∀ x ∈ V i, ∃ γ ∈ ineffectiveKernel, ∀ᶠ y in 𝓝 x, M y = γ * g i y := by
  classical
  rcases (tube ρ).eq_empty_or_nonempty with he | hne
  · refine ⟨fun _ => 1, ⟨contDiffOn_const, fun x _ => one_mem _⟩, fun i x hx => ?_⟩
    have := hsub i hx
    rw [he] at this
    exact absurd this (notMem_empty x)
  have := simplyConnectedSpace_tube hne
  have := locallyPathConnectedSpace_tube ρ
  let U : ι → Set (tube ρ) := fun i => Subtype.val ⁻¹' V i
  have hloc : ∀ i j, ∀ p ∈ U i ∩ U j, ∀ᶠ q in 𝓝 p, transitionCocycle V g hG i j q = transitionCocycle V g hG i j p := by
    intro i j p hp
    have hO : IsOpen (V i ∩ V j) := (hV i).inter (hV j)
    have hc : ContinuousOn (fun y => g i y * star (g j y)) (V i ∩ V j) :=
      ((hg i).contDiffOn.continuousOn.mono inter_subset_left).mul
        (continuous_star.comp_continuousOn ((hg j).contDiffOn.continuousOn.mono inter_subset_right))
    have h1 := eventually_eq_of_continuousOn_mem_ineffectiveKernel hO hc (fun y hy => hG i j y hy) hp
    have h2 : ∀ᶠ y in 𝓝 (p : RealFourSpace), y ∈ V i ∩ V j := hO.mem_nhds hp
    have h3 := (continuous_subtype_val.tendsto p).eventually (h1.and h2)
    filter_upwards [h3] with q hq
    apply Subtype.ext
    rw [cocycle_val_eq_mul_star V g hG hq.2, cocycle_val_eq_mul_star V g hG hp]
    exact hq.1
  have hcoc : ∀ i j k, ∀ p ∈ U i ∩ U j ∩ U k,
      transitionCocycle V g hG i j p * transitionCocycle V g hG j k p = transitionCocycle V g hG i k p := by
    intro i j k p hp
    apply Subtype.ext
    rw [ineffectiveKernel_mul_val, cocycle_val_eq_mul_star V g hG ⟨hp.1.1, hp.1.2⟩, cocycle_val_eq_mul_star V g hG ⟨hp.1.2, hp.2⟩,
      cocycle_val_eq_mul_star V g hG ⟨hp.1.1, hp.2⟩]
    have hu := Unitary.star_mul_self_of_mem ((hg j).mem_unitary p hp.1.2)
    calc g i p * star (g j p) * (g j p * star (g k p))
        = g i p * (star (g j p) * g j p) * star (g k p) := by simp only [mul_assoc]
      _ = g i p * star (g k p) := by rw [hu, mul_one]
  obtain ⟨η, hηl, hηc⟩ := (Fact.out : LocallyConstantCocycleIsCoboundary) (tube ρ) IneffectiveKernel ι U (transitionCocycle V g hG)
    (fun i => (hV i).preimage continuous_subtype_val) (fun p => hcov p p.2) hloc hcoc
  let idx : ∀ x, x ∈ tube ρ → ι := fun x h => Classical.choose (hcov x h)
  have hidx : ∀ x (h : x ∈ tube ρ), x ∈ V (idx x h) := fun x h => Classical.choose_spec (hcov x h)
  let M : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun x =>
    if h : x ∈ tube ρ then star (η (idx x h) ⟨x, h⟩).1 * g (idx x h) x else 1
  have hind : ∀ i x (hx : x ∈ V i), M x = star (η i ⟨x, hsub i hx⟩).1 * g i x := by
    intro i x hx
    have hT := hsub i hx
    simp only [M, dif_pos hT]
    set j := idx x hT
    have hj : x ∈ V j := hidx x hT
    have e := congrArg Subtype.val (hηc j i ⟨x, hT⟩ ⟨hj, hx⟩)
    rw [ineffectiveKernel_mul_val, cocycle_val_eq_mul_star V g hG (p := ⟨x, hT⟩) ⟨hj, hx⟩] at e
    rw [← e, star_mul, star_mul, star_star, mul_assoc, mul_assoc,
      Unitary.star_mul_self_of_mem ((hg j).mem_unitary x hj), mul_one]
  have hev : ∀ i x (hx : x ∈ V i), ∀ᶠ y in 𝓝 x, M y = star (η i ⟨x, hsub i hx⟩).1 * g i y := by
    intro i x hx
    set p : tube ρ := ⟨x, hsub i hx⟩
    have hS : {q : tube ρ | η i q = η i p} ∈ 𝓝 p := hηl i p hx
    have himg := (isOpen_tube_of_coveringHypothesis ρ).isOpenMap_subtype_val.image_mem_nhds hS
    filter_upwards [himg, (hV i).mem_nhds hx] with y hy hyV
    obtain ⟨q, hq, rfl⟩ := hy
    rw [hind i q.1 hyV]
    have : η i ⟨q.1, hsub i hyV⟩ = η i p := hq
    rw [this]
  refine ⟨M, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun i x hx => ⟨_, ineffectiveKernel_star_mem (η i _).2, hev i x hx⟩⟩
  · obtain ⟨i, hi⟩ := hcov x hx
    refine ContDiffAt.contDiffWithinAt ?_
    exact (contDiffAt_const.mul ((hg i).contDiffOn.contDiffAt ((hV i).mem_nhds hi))).congr_of_eventuallyEq
      (hev i x hi)
  · obtain ⟨i, hi⟩ := hcov x hx
    rw [hind i x hi]
    exact mul_mem (Unitary.star_mem (η i _).2.1) ((hg i).mem_unitary x hi)

end UnitarizingGaugeMap
end MonopoleEquations
