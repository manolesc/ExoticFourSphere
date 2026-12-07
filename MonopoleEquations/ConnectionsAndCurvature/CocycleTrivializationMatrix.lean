import MonopoleEquations.ConnectionsAndCurvature.StarDotProductUnitary
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CocycleTrivialization

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R]
  {ι : Type} [Fintype ι] {Ω : Set RealFourSpace} {V : ι → Set RealFourSpace} {k : ι → ι → RealFourSpace → R} {χ : ι → RealFourSpace → ℝ}

def overlapIndicator (V : ι → Set RealFourSpace) (k : ι → ι → RealFourSpace → R) (a b : ι) : RealFourSpace → R := (V a ∩ V b).indicator (k a b)

def weightedFrame (χ : ι → RealFourSpace → ℝ) (V : ι → Set RealFourSpace) (k : ι → ι → RealFourSpace → R) (c : ι) (y : RealFourSpace) : ι → R :=
  fun a => χ a y • overlapIndicator V k a c y

def projectorMatrix (χ : ι → RealFourSpace → ℝ) (V : ι → Set RealFourSpace) (k : ι → ι → RealFourSpace → R) (a b : ι) (y : RealFourSpace) : R :=
  (χ a y * χ b y) • overlapIndicator V k a b y

def trivializationMatrix (χ : ι → RealFourSpace → ℝ) (V : ι → Set RealFourSpace) (k : ι → ι → RealFourSpace → R) (a b : ι) (y : RealFourSpace) : R :=
  χ b y • overlapIndicator V k a b y

variable (hu : ∀ a b, ∀ y ∈ V a ∩ V b, k a b y ∈ unitary R)
  (hc : ∀ a b c, ∀ y ∈ V a ∩ V b ∩ V c, k a b y * k b c y = k a c y)
include hu hc

theorem cocycle_self_eq_one {a : ι} {y : RealFourSpace} (hy : y ∈ V a) : k a a y = 1 := by
  have h1 := hc a a a y ⟨⟨hy, hy⟩, hy⟩
  have h2 := (Unitary.mem_iff.1 (hu a a y ⟨hy, hy⟩)).1
  calc k a a y = star (k a a y) * k a a y * k a a y := by rw [h2, one_mul]
    _ = star (k a a y) * (k a a y * k a a y) := mul_assoc _ _ _
    _ = 1 := by rw [h1, h2]

theorem cocycle_swap_eq_star {a b : ι} {y : RealFourSpace} (ha : y ∈ V a) (hb : y ∈ V b) : k b a y = star (k a b y) := by
  have h1 := hc a b a y ⟨⟨ha, hb⟩, ha⟩
  rw [cocycle_self_eq_one hu hc ha] at h1
  have h2 := (Unitary.mem_iff.1 (hu a b y ⟨ha, hb⟩)).1
  calc k b a y = star (k a b y) * k a b y * k b a y := by rw [h2, one_mul]
    _ = star (k a b y) := by rw [mul_assoc, h1, mul_one]

theorem starDotProduct_weightedFrame_self (hχ : IsSquarePartitionOfUnity Ω V χ) {c : ι} {y : RealFourSpace} (hy : y ∈ Ω) (hyc : y ∈ V c) :
    starDotProduct (weightedFrame χ V k c y) (weightedFrame χ V k c y) = 1 := by
  have key : ∀ a, star (weightedFrame χ V k c y a) * weightedFrame χ V k c y a = (χ a y ^ 2) • (1 : R) := by
    intro a
    by_cases ha : y ∈ V a
    · have hm : y ∈ V a ∩ V c := ⟨ha, hyc⟩
      simp only [weightedFrame, overlapIndicator, Set.indicator_of_mem hm, star_smul, star_trivial, smul_mul_smul_comm,
        (Unitary.mem_iff.1 (hu a c y hm)).1, sq]
    · simp [weightedFrame, hχ.apply_eq_zero_of_not_mem hy ha]
  simp only [starDotProduct, key, ← Finset.sum_smul, hχ.sum_sq_eq_one y hy, one_smul]

theorem projectorMatrix_eq_weightedFrame_mul_star (hχ : IsSquarePartitionOfUnity Ω V χ) {c : ι} {y : RealFourSpace} (hy : y ∈ Ω) (hyc : y ∈ V c) (a b : ι) :
    projectorMatrix χ V k a b y = weightedFrame χ V k c y a * star (weightedFrame χ V k c y b) := by
  by_cases ha : y ∈ V a
  · by_cases hb : y ∈ V b
    · simp only [projectorMatrix, weightedFrame, overlapIndicator, Set.indicator_of_mem (Set.mem_inter ha hb),
        Set.indicator_of_mem (Set.mem_inter ha hyc),
        Set.indicator_of_mem (Set.mem_inter hb hyc), star_smul, star_trivial,
        smul_mul_smul_comm, ← cocycle_swap_eq_star hu hc hb hyc, hc a c b y ⟨⟨ha, hyc⟩, hb⟩]
    · simp [projectorMatrix, weightedFrame, hχ.apply_eq_zero_of_not_mem hy hb]
  · simp [projectorMatrix, weightedFrame, hχ.apply_eq_zero_of_not_mem hy ha]

theorem trivializationMatrix_eq_star_weightedFrame (hχ : IsSquarePartitionOfUnity Ω V χ) {a : ι} {y : RealFourSpace} (hy : y ∈ Ω) (hya : y ∈ V a) (b : ι) :
    trivializationMatrix χ V k a b y = star (weightedFrame χ V k a y b) := by
  by_cases hb : y ∈ V b
  · simp only [trivializationMatrix, weightedFrame, overlapIndicator, Set.indicator_of_mem (Set.mem_inter hya hb),
      Set.indicator_of_mem (Set.mem_inter hb hya), star_smul, star_trivial,
      cocycle_swap_eq_star hu hc hya hb, star_star]
  · simp [trivializationMatrix, weightedFrame, hχ.apply_eq_zero_of_not_mem hy hb]

theorem cocycle_mul_trivializationMatrix (hχ : IsSquarePartitionOfUnity Ω V χ) {a b : ι} {y : RealFourSpace} (hy : y ∈ Ω) (ha : y ∈ V a) (hb : y ∈ V b)
    (c : ι) : k a b y * trivializationMatrix χ V k b c y = trivializationMatrix χ V k a c y := by
  by_cases hcc : y ∈ V c
  · have e1 : overlapIndicator V k b c y = k b c y := Set.indicator_of_mem (Set.mem_inter hb hcc) _
    have e2 : overlapIndicator V k a c y = k a c y := Set.indicator_of_mem (Set.mem_inter ha hcc) _
    simp only [trivializationMatrix, e1, e2, mul_smul_comm, hc a b c y ⟨⟨ha, hb⟩, hcc⟩]
  · simp [trivializationMatrix, hχ.apply_eq_zero_of_not_mem hy hcc]

end

end CocycleTrivialization
end MonopoleEquations
