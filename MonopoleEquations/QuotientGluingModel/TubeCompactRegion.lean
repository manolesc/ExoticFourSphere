import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.TubeShearCutoffs.LocalInverseOfLocalDiffeomorph

open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.TubeCompactness

lemma isOpen_image_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {W : Set ComplexTwoSpace} (hW : IsOpen W) (hφ : ∀ p ∈ W, IsSmoothLocalDiffeomorphAt φ p) :
    IsOpen (φ '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨g, -, -, hev⟩ := FourManifoldQuotient.LocalInverseInOpenSet.exists_localInverse_mem_of_isSmoothLocalDiffeomorphAt (hφ p hp) hW hp
  filter_upwards [hev] with v hv
  exact ⟨g v, hv.1, hv.2⟩

lemma isOpen_image_of_subset_genericLocus {φ : ComplexTwoSpace → ComplexTwoSpace} {W : Set ComplexTwoSpace} (hW : IsOpen W) (hWM : W ⊆ genericLocus)
    (hφ : ∀ u ∈ genericLocus, IsSmoothLocalDiffeomorphAt φ u) : IsOpen (φ '' W) :=
  isOpen_image_of_isSmoothLocalDiffeomorphAt hW fun p hp => hφ p (hWM hp)

lemma image_subset_genericLocus {φ : ComplexTwoSpace → ComplexTwoSpace} {W : Set ComplexTwoSpace} (hWM : W ⊆ genericLocus) (hφ : MapsTo φ genericLocus genericLocus) : φ '' W ⊆ genericLocus := by
  rintro _ ⟨p, hp, rfl⟩
  exact hφ (hWM hp)

def compactRegion (η η' : ℝ) : Set ComplexTwoSpace := {u | η ≤ ‖u.1‖ ∧ ‖u.1‖ ≤ η⁻¹ ∧ η' ≤ ‖u.2 - 1‖ ∧
  η' * ‖(1 + u.1) * u.2 - 1‖ ≤ ‖u.1 * u.2 - 1‖ ∧ η' * ‖u.2 - 1‖ ≤ ‖(1 + u.1) * u.2 - 1‖ ∧
  η' * ‖u.1 * u.2 - 1‖ ≤ 1}

lemma isClosed_compactRegion (η η' : ℝ) : IsClosed (compactRegion η η') := by
  have c1 : Continuous fun u : ComplexTwoSpace => ‖u.1‖ := continuous_fst.norm
  have c2 : Continuous fun u : ComplexTwoSpace => ‖u.2 - 1‖ := (continuous_snd.sub continuous_const).norm
  have cb : Continuous fun u : ComplexTwoSpace => ‖u.1 * u.2 - 1‖ :=
    ((continuous_fst.mul continuous_snd).sub continuous_const).norm
  have cc : Continuous fun u : ComplexTwoSpace => ‖(1 + u.1) * u.2 - 1‖ :=
    (((continuous_const.add continuous_fst).mul continuous_snd).sub continuous_const).norm
  exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
    ((isClosed_le continuous_const c2).inter ((isClosed_le (continuous_const.mul cc) cb).inter
    ((isClosed_le (continuous_const.mul c2) cc).inter
      (isClosed_le (continuous_const.mul cb) continuous_const)))))

lemma isBounded_compactRegion {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') : Bornology.IsBounded (compactRegion η η') := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨η⁻¹ + (η'⁻¹ + 1) / η, fun u hu => ?_⟩
  obtain ⟨h1, h2, -, -, -, h6⟩ := hu
  have hb : ‖u.1 * u.2 - 1‖ ≤ 1 / η' := (le_div_iff₀' hη').2 h6
  have h7 : ‖u.1 * u.2‖ ≤ ‖u.1 * u.2 - 1‖ + 1 := by
    simpa using norm_add_le (u.1 * u.2 - 1) 1
  rw [norm_mul] at h7
  have h8 : η * ‖u.2‖ ≤ η'⁻¹ + 1 := by
    rw [one_div] at hb; nlinarith [norm_nonneg u.2]
  have h9 : ‖u.2‖ ≤ (η'⁻¹ + 1) / η := (le_div_iff₀' hη).2 h8
  have h0 : 0 ≤ η⁻¹ := inv_nonneg.2 hη.le
  have h0' : 0 ≤ (η'⁻¹ + 1) / η := div_nonneg (by positivity) hη.le
  exact norm_prod_le_iff.2 ⟨by linarith, by linarith⟩

lemma isCompact_compactRegion {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') : IsCompact (compactRegion η η') :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_compactRegion η η') (isBounded_compactRegion hη hη')

lemma compactRegion_subset_genericLocus {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') : compactRegion η η' ⊆ genericLocus := by
  rintro u ⟨h1, -, h3, h4, h5, -⟩
  have hx : u.1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hη h1)
  have hs : u.2 ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at h3; linarith
  have hc : 0 < ‖(1 + u.1) * u.2 - 1‖ := lt_of_lt_of_le (by nlinarith) h5
  have hb : 0 < ‖u.1 * u.2 - 1‖ := lt_of_lt_of_le (by nlinarith) h4
  exact ⟨hx, hs, sub_ne_zero.1 (norm_pos_iff.1 hb), sub_ne_zero.1 (norm_pos_iff.1 hc)⟩

lemma negInversionSymmetry_snd_sub_one (v : ComplexTwoSpace) (hx : v.1 ≠ 0) (hb : v.1 * v.2 ≠ 1) (ha : v.2 ≠ 1) :
    (negInversionSymmetry v).2 - 1 = ((1 + v.1) * v.2 - 1) / (1 - v.2) := by
  obtain ⟨x, s⟩ := v
  simp only at hx hb ha ⊢
  have h1 : 1 - x * s ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  have h2 : x * s - 1 ≠ 0 := sub_ne_zero.2 hb
  have h3 : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hB : (-x) * (s / (1 - x * s)) = x * s / (x * s - 1) := by
    field_simp; ring
  have hD : (1 + (-x)⁻¹) * (x * s / (x * s - 1)) - 1 = (1 - s) / (x * s - 1) := by
    field_simp; ring
  simp only [negInversionSymmetry, deckInvolution, inversionSymmetry, negationSymmetry]
  rw [hB, hD, div_div_div_cancel_right₀ h2]
  field_simp; ring

lemma div_sub_one_eq_neg_mul_sub_one_div (x s : ℂ) (hc : (1 + x) * s - 1 ≠ 0) :
    s / ((1 + x) * s - 1) - 1 = -(x * s - 1) / ((1 + x) * s - 1) := by
  rw [div_sub_one hc]; congr 1; ring

lemma sub_one_div_one_sub_eq_one_div_mul_sub_one (x s : ℂ) (hc : (1 + x) * s - 1 ≠ 0) :
    ((1 + x) * (s / ((1 + x) * s - 1)) - 1) / (1 - s / ((1 + x) * s - 1)) = 1 / (x * s - 1) := by
  have e1 : (1 + x) * (s / ((1 + x) * s - 1)) - 1 = 1 / ((1 + x) * s - 1) := by
    rw [mul_div_assoc', div_sub_one hc]; congr 1; ring
  have e2 : 1 - s / ((1 + x) * s - 1) = (x * s - 1) / ((1 + x) * s - 1) := by
    rw [one_sub_div hc]; congr 1; ring
  rw [e1, e2, div_div_div_cancel_right₀ hc]

end MonopoleEquations.TubeCompactness
