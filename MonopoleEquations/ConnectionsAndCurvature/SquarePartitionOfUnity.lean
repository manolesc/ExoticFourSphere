import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CocycleTrivialization

structure IsSquarePartitionOfUnity {ι : Type} [Fintype ι] (Ω : Set RealFourSpace) (V : ι → Set RealFourSpace) (χ : ι → RealFourSpace → ℝ) : Prop where
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (χ a) Ω
  sum_sq_eq_one : ∀ y ∈ Ω, ∑ a, χ a y ^ 2 = 1
  eventually_eq_zero_of_not_mem : ∀ a, ∀ y ∈ Ω, y ∉ V a → ∀ᶠ x in 𝓝 y, χ a x = 0

theorem IsSquarePartitionOfUnity.apply_eq_zero_of_not_mem {ι : Type} [Fintype ι] {Ω : Set RealFourSpace} {V : ι → Set RealFourSpace} {χ : ι → RealFourSpace → ℝ}
    (hχ : IsSquarePartitionOfUnity Ω V χ) {a : ι} {y : RealFourSpace} (hy : y ∈ Ω) (ha : y ∉ V a) : χ a y = 0 :=
  (hχ.eventually_eq_zero_of_not_mem a y hy ha).self_of_nhds

theorem exists_isSquarePartitionOfUnity {ι : Type} [Fintype ι] {Ω : Set RealFourSpace} {V : ι → Set RealFourSpace}
    (hV : ∀ a, IsOpen (V a)) (hcov : ∀ y ∈ Ω, ∃ a, y ∈ V a) : ∃ χ, IsSquarePartitionOfUnity Ω V χ := by
  choose ρ hρs hρc hρr using fun a => (hV a).exists_contDiff_support_eq (n := ⊤)
  have hρ0 : ∀ a y, 0 ≤ ρ a y := fun a y => (hρr a (Set.mem_range_self y)).1
  set N : ℝ := (Fintype.card ι : ℝ) + 1
  set θ : ι → RealFourSpace → ℝ := fun a y => Real.smoothTransition (N * ρ a y - ∑ b, ρ b y) with hθ
  have hθc : ∀ a, ContDiff ℝ ∞ (θ a) := fun a =>
    Real.smoothTransition.contDiff.comp (((contDiff_const.mul (hρc a)).sub
      (ContDiff.sum fun b _ => hρc b)))
  have hpos : ∀ y ∈ Ω, ∃ a, 0 < θ a y := by
    intro y hy
    obtain ⟨b, hb⟩ := hcov y hy
    have hb' : 0 < ρ b y := lt_of_le_of_ne (hρ0 b y) (fun h => by
      have : y ∈ Function.support (ρ b) := by rw [hρs b]; exact hb
      exact this h.symm)
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => ρ a y) ⟨b, Finset.mem_univ _⟩
    refine ⟨a, Real.smoothTransition.pos_of_pos ?_⟩
    have h1 : ∑ c, ρ c y ≤ ∑ _c : ι, ρ a y := Finset.sum_le_sum fun c _ => ha c (Finset.mem_univ _)
    have h2 : ρ b y ≤ ρ a y := ha b (Finset.mem_univ _)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    simp only [N]
    nlinarith
  set T : RealFourSpace → ℝ := fun y => ∑ a, θ a y ^ 2 with hT
  have hTpos : ∀ y ∈ Ω, 0 < T y := by
    intro y hy
    obtain ⟨a, ha⟩ := hpos y hy
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun a => θ a y ^ 2)
      (fun c _ => sq_nonneg _) (Finset.mem_univ a))
  have hTc : ContDiff ℝ ∞ T := ContDiff.sum fun a _ => (hθc a).pow 2
  refine ⟨fun a y => θ a y / Real.sqrt (T y), ⟨?_, ?_, ?_⟩⟩
  · intro a y hy
    have hs : Real.sqrt (T y) ≠ 0 := (Real.sqrt_pos.2 (hTpos y hy)).ne'
    exact ((hθc a).contDiffAt.div (hTc.contDiffAt.sqrt (hTpos y hy).ne') hs).contDiffWithinAt
  · intro y hy
    simp only [div_pow, Real.sq_sqrt (hTpos y hy).le]
    rw [← Finset.sum_div]
    exact div_self (hTpos y hy).ne'
  · intro a y hy ha
    have hρy : ρ a y = 0 := by
      by_contra h
      have : y ∈ Function.support (ρ a) := h
      rw [hρs a] at this
      exact ha this
    have hσ : 0 < ∑ b, ρ b y := by
      obtain ⟨b, hb⟩ := hcov y hy
      have hb' : 0 < ρ b y := lt_of_le_of_ne (hρ0 b y) (fun h => by
        have : y ∈ Function.support (ρ b) := by rw [hρs b]; exact hb
        exact this h.symm)
      exact lt_of_lt_of_le hb' (Finset.single_le_sum (f := fun b => ρ b y)
        (fun c _ => hρ0 c y) (Finset.mem_univ b))
    have hc : Continuous fun x => N * ρ a x - ∑ b, ρ b x :=
      (continuous_const.mul (hρc a).continuous).sub
        (continuous_finsetSum _ fun b _ => (hρc b).continuous)
    have hlt : (fun x => N * ρ a x - ∑ b, ρ b x) y < (fun _ => (0 : ℝ)) y := by
      simp only [hρy, mul_zero, zero_sub]; linarith
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hlt] with x hx
    simp only [θ, Real.smoothTransition.zero_of_nonpos hx.le, zero_div]

theorem contDiffOn_smul_indicator {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U S : Set RealFourSpace}
    (hU : IsOpen U) (hS : IsOpen S) {φ : RealFourSpace → ℝ} {f : RealFourSpace → F}
    (hφ : ContDiffOn ℝ ∞ φ U) (hf : ContDiffOn ℝ ∞ f S)
    (hvan : ∀ y ∈ U, y ∉ S → ∀ᶠ x in 𝓝 y, φ x = 0) :
    ContDiffOn ℝ ∞ (fun y => φ y • S.indicator f y) U := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hyS : y ∈ S
  · have h1 : ContDiffAt ℝ ∞ (fun y => φ y • f y) y :=
      (hφ.contDiffAt (hU.mem_nhds hy)).smul (hf.contDiffAt (hS.mem_nhds hyS))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hyS] with x hx
    simp [Set.indicator_of_mem hx]
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hvan y hy hyS] with x hx
    simp [hx]

end CocycleTrivialization
end MonopoleEquations
