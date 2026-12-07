import FourManifoldQuotient.RankSumHomology.AlternatingRankSumStatements
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.FiniteCWComplexIntegralHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.IsLocalHomeomorph

open scoped Manifold ContDiff Topology
open Set Metric

namespace FourManifoldQuotient.FillingDoubleCover

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

theorem finiteHomologyVanishingAbove_four (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] :
    FiniteHomologyVanishingAbove X 4 where
  module_finite k := ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.finite_singularHomology_int (𝓡 4) (M := X) k
  subsingleton_of_lt k hk := ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.subsingleton_singularHomology_int_of_finrank_lt (𝓡 4) (M := X) k
    (by rw [finrank_euclideanSpace_fin]; omega)

theorem hasFiniteHomology_and_truncatedAlternatingRankSum_eq (hB : AlternatingRankSumBasicProperties) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] :
    HasFiniteHomology X ∧ ∀ c, HasAlternatingRankSum X c → truncatedAlternatingRankSum X 5 = c :=
  ⟨⟨4, finiteHomologyVanishingAbove_four X⟩, fun c hc => hB.2.2.1 X c 4 hc (finiteHomologyVanishingAbove_four X)⟩

theorem hasFiniteHomology_of_hasAlternatingRankSum {Y : Type} [TopologicalSpace Y] {c : ℤ} (h : HasAlternatingRankSum Y c) : HasFiniteHomology Y :=
  let ⟨d, hd, _⟩ := h; ⟨d, hd⟩

theorem hasAlternatingRankSum_of_homeomorph (hB : AlternatingRankSumBasicProperties) {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) {c : ℤ} (h : HasAlternatingRankSum Y c) : HasAlternatingRankSum Z c :=
  hB.2.2.2.1 Y Z c e.toHomotopyEquiv h

theorem hasFiniteHomology_of_homeomorph {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) (h : HasFiniteHomology Y) : HasFiniteHomology Z :=
  let ⟨d, hd⟩ := h; ⟨d, hd.of_homeomorph e⟩

theorem hasAlternatingRankSum_torus_prod (hB : AlternatingRankSumBasicProperties) (hC : AlternatingRankSumProdCircleZero) (S : Type) [TopologicalSpace S]
    (hS : HasFiniteHomology S) : HasAlternatingRankSum (CircleProdCircle × S) 0 := by
  have h1 := hC S (Or.inl hS)
  have h2 := hC (S × Circle) (Or.inl (hasFiniteHomology_of_hasAlternatingRankSum h1.1))
  exact hasAlternatingRankSum_of_homeomorph hB ((Homeomorph.prodAssoc S Circle Circle).trans
    (Homeomorph.prodComm S (Circle × Circle))) h2.1

theorem hasFiniteHomology_of_contractible (hB : AlternatingRankSumBasicProperties) (S : Type) [TopologicalSpace S] [ContractibleSpace S] :
    HasFiniteHomology S := hasFiniteHomology_of_hasAlternatingRankSum (hB.2.2.2.2.1 S)

noncomputable def circleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    show z / (‖z‖ : ℂ) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 hz)]⟩

theorem coe_circleOfNeZero (z : ℂ) (hz : z ≠ 0) : ((circleOfNeZero z hz : Circle) : ℂ) = z / (‖z‖ : ℂ) := rfl

noncomputable def polarCoordPuncturedDisc : ↥(ball (0 : ℂ) 1 \ {0}) ≃ₜ ↥(Ioo (0 : ℝ) 1) × Circle where
  toFun z := (⟨‖z.1‖, norm_pos_iff.2 z.2.2, mem_ball_zero_iff.1 z.2.1⟩, circleOfNeZero z.1 z.2.2)
  invFun p := ⟨(p.1.1 : ℂ) * (p.2 : ℂ), by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos p.1.2.1]; exact p.1.2.2
    · simp only [mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero, Circle.coe_ne_zero,
        or_false]; exact p.1.2.1.ne'⟩
  left_inv z := by
    apply Subtype.ext
    have h : (‖z.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2.2)
    show (‖z.1‖ : ℂ) * (z.1 / (‖z.1‖ : ℂ)) = z.1
    field_simp
  right_inv p := by
    have hr : 0 < p.1.1 := p.1.2.1
    have hn : ‖(p.1.1 : ℂ) * (p.2 : ℂ)‖ = p.1.1 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    refine Prod.ext (Subtype.ext hn) ?_
    apply Subtype.ext
    show ((p.1.1 : ℂ) * (p.2 : ℂ)) / (‖(p.1.1 : ℂ) * (p.2 : ℂ)‖ : ℂ) = p.2
    rw [hn]
    have : (p.1.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    field_simp
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_norm.comp continuous_subtype_val) _)
      ?_
    refine Continuous.subtype_mk ?_ _
    exact Continuous.div continuous_subtype_val (Complex.continuous_ofReal.comp
      (continuous_norm.comp continuous_subtype_val))
      (fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2.2))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)

theorem hasFiniteHomology_ball (hB : AlternatingRankSumBasicProperties) : HasFiniteHomology ↥(ball (0 : ℂ) 1) := by
  have : ContractibleSpace ↥(ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact hasFiniteHomology_of_contractible hB _

theorem hasFiniteHomology_ball_diff_zero (hB : AlternatingRankSumBasicProperties) (hC : AlternatingRankSumProdCircleZero) : HasFiniteHomology ↥(ball (0 : ℂ) 1 \ {0}) := by
  have : ContractibleSpace ↥(Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1/2, by norm_num, by norm_num⟩
  exact hasFiniteHomology_of_homeomorph polarCoordPuncturedDisc.symm (hasFiniteHomology_of_hasAlternatingRankSum (hC _ (Or.inl (hasFiniteHomology_of_contractible hB _))).1)

theorem hasAlternatingRankSum_univ_prod (hB : AlternatingRankSumBasicProperties) (hC : AlternatingRankSumProdCircleZero) (S : Set ℂ) (hS : HasFiniteHomology ↥S) :
    HasAlternatingRankSum ↥(univ ×ˢ S : Set (CircleProdCircle × ℂ)) 0 :=
  hasAlternatingRankSum_of_homeomorph hB (((Homeomorph.Set.univ CircleProdCircle).prodCongr (Homeomorph.refl _)).symm.trans
    (Homeomorph.Set.prod univ S).symm) (hasAlternatingRankSum_torus_prod hB hC _ hS)

noncomputable def homeomorphImageOfSubset {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] (b : A → Y)
    (P S : Set A) (hSP : S ⊆ P) (hβ : Topology.IsEmbedding (fun p : ↥P => b p.1)) :
    ↥S ≃ₜ ↥(b '' S) :=
  ((hβ.comp (Topology.IsEmbedding.inclusion hSP)).toHomeomorph).trans
    (Homeomorph.setCongr (by
      ext y
      constructor
      · rintro ⟨s, rfl⟩; exact ⟨s.1, s.2, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩))

theorem hasAlternatingRankSum_compl_range_zeroSection (hB : AlternatingRankSumBasicProperties) (hMV : AlternatingRankSumOpenUnionFormula) (hC : AlternatingRankSumProdCircleZero)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] (b : CircleProdCircle × ℂ → Y)
    (hinj : InjOn b (univ ×ˢ ball 0 1))
    (hloc : ∀ p ∈ (univ ×ˢ ball (0 : ℂ) 1 : Set (CircleProdCircle × ℂ)), ∃ Φ : OpenPartialHomeomorph (CircleProdCircle × ℂ) Y,
      p ∈ Φ.source ∧ EqOn b Φ Φ.source)
    (hY : HasFiniteHomology Y) :
    HasFiniteHomology ↥(range fun t => b (t, 0))ᶜ ∧
      ∀ c, HasAlternatingRankSum Y c → HasAlternatingRankSum ↥(range fun t => b (t, 0))ᶜ c := by
  have hPo : IsOpen (univ ×ˢ ball (0 : ℂ) 1 : Set (CircleProdCircle × ℂ)) := isOpen_univ.prod isOpen_ball
  have hLH : IsLocalHomeomorphOn b (univ ×ˢ ball 0 1) := IsLocalHomeomorphOn.mk b _ hloc
  have hβ : IsLocalHomeomorph (fun p : ↥(univ ×ˢ ball (0 : ℂ) 1 : Set (CircleProdCircle × ℂ)) => b p.1) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hLH.comp hPo.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun x _ => x.2))
  have hβe : Topology.IsOpenEmbedding
      (fun p : ↥(univ ×ˢ ball (0 : ℂ) 1 : Set (CircleProdCircle × ℂ)) => b p.1) :=
    hβ.isOpenEmbedding_of_injective (fun x y h => Subtype.ext (hinj x.2 y.2 h))
  have hUo : IsOpen (b '' (univ ×ˢ ball 0 1)) := by
    have := hβe.isOpen_range
    rwa [← image_eq_range] at this
  have hKc : IsClosed (range fun t => b (t, 0)) := by
    refine (isCompact_range ?_).isClosed
    rw [continuous_iff_continuousAt]; intro t
    exact ContinuousAt.comp (g := b) (hLH.continuousAt (x := (t, 0)) ⟨mem_univ _, by simp⟩)
      (continuous_id.prodMk continuous_const).continuousAt
  have hUV : b '' (univ ×ˢ ball 0 1) ∪ (range fun t => b (t, 0))ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ range fun t => b (t, 0)
    · obtain ⟨t, rfl⟩ := hy; exact Or.inl ⟨(t, 0), ⟨mem_univ _, by simp⟩, rfl⟩
    · exact Or.inr hy
  have hI : b '' (univ ×ˢ ball 0 1) ∩ (range fun t => b (t, 0))ᶜ =
      b '' (univ ×ˢ (ball 0 1 \ {0})) := by
    ext y; constructor
    · rintro ⟨⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩, hK'⟩
      refine ⟨(t, z), ⟨mem_univ _, hz, fun h0 => hK' ⟨t, ?_⟩⟩, rfl⟩
      have h0' : z = 0 := h0
      simp [h0']
    · rintro ⟨⟨t, z⟩, ⟨-, hz, hz0⟩, rfl⟩
      refine ⟨⟨(t, z), ⟨mem_univ _, hz⟩, rfl⟩, ?_⟩
      rintro ⟨t', ht'⟩
      have := hinj ⟨mem_univ _, (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)⟩ ⟨mem_univ _, hz⟩ ht'
      exact hz0 (congrArg Prod.snd this).symm
  have hχU : HasAlternatingRankSum ↥(b '' (univ ×ˢ ball 0 1)) 0 :=
    hasAlternatingRankSum_of_homeomorph hB (homeomorphImageOfSubset b _ _ subset_rfl hβe.isEmbedding)
      (hasAlternatingRankSum_univ_prod hB hC _ (hasFiniteHomology_ball hB))
  have hχI : HasAlternatingRankSum ↥(b '' (univ ×ˢ ball 0 1) ∩ (range fun t => b (t, 0))ᶜ) 0 := by
    rw [hI]
    exact hasAlternatingRankSum_of_homeomorph hB (homeomorphImageOfSubset b _ _ (prod_mono subset_rfl sdiff_subset) hβe.isEmbedding)
      (hasAlternatingRankSum_univ_prod hB hC _ (hasFiniteHomology_ball_diff_zero hB hC))
  have hMV' := hMV Y _ _ hUo hKc.isOpen_compl
  have hUn : HasFiniteHomology ↥(b '' (univ ×ˢ ball 0 1) ∪ (range fun t => b (t, 0))ᶜ) := by
    rw [hUV]; exact hasFiniteHomology_of_homeomorph (Homeomorph.Set.univ Y).symm hY
  have hV := (hMV'.2.1 hUn (hasFiniteHomology_of_hasAlternatingRankSum hχI)).2
  refine ⟨hV, fun c hc => ?_⟩
  obtain ⟨c', hc'⟩ := hB.1 _ hV
  have h1 := hMV'.1 0 c' 0 hχU hc' hχI
  rw [hUV] at h1
  have h2 := hasAlternatingRankSum_of_homeomorph hB (Homeomorph.Set.univ Y) h1
  have := hB.2.1 Y _ _ hc h2
  rw [this]; simpa using hc'

end FourManifoldQuotient.FillingDoubleCover
