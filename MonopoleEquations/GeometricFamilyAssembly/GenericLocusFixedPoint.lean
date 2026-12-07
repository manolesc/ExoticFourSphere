import MonopoleEquations.GeometricFamilyAssembly.NeckPointSectorRelations
import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open NeckCharts
theorem exists_fixedPoint [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold]
    [Fact TruncatedHeightProperties] [Fact AdmissiblePushMonotone] : CompactGenericLocusInShallowRegion := by
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties)] with c DB LA
  refine ⟨⟨(1, 0), by simp [genericLocus]⟩, fun K KM hK => ?_⟩
  obtain ⟨mK, mK0, hmK⟩ := exists_lt_relativeNormalSize_of_isCompact DB.1 hK KM
  obtain ⟨S, hS⟩ : ∃ S, ∀ z ∈ K, ∀ D, c.depth D z ≤ S := by
    obtain ⟨S, hS⟩ := hK.bddAbove_image (f := fun z => ∑ D, c.depth D z) (continuousOn_finsetSum _ fun D _ z hz =>
      ((LA D).1 _ (KM hz)).1.self_of_nhds.continuousAt.continuousWithinAt)
    exact ⟨S, fun z hz D => (Finset.single_le_sum (f := fun D => c.depth D z)
      (fun D _ => ((LA D).1 _ (KM hz)).2.1) (Finset.mem_univ D)).trans (hS ⟨z, hz, rfl⟩)⟩
  have t2 : Tendsto (fun L : ℝ => Real.exp (-L / 100)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num))
  filter_upwards [t2.eventually (eventually_lt_nhds mK0), eventually_ge_atTop |S|,
    (show Tendsto sixteenthRoot atTop atTop from tendsto_rpow_atTop (by norm_num)).eventually_gt_atTop |S|] with L e2 e3 e5
  rintro g hk rfl hg z hz
  have N := (Fact.out : NormalizationPropertiesHold) g hg
  have NB := (Fact.out : NeighborPropertiesHold) g hg
  have S0 := abs_nonneg S
  have S1 := le_abs_self S
  have far : IsFarFromWalls g z := isFarFromWalls_of_relativeNormalSize_gt hg ((Fact.out : TubeStripPropertiesHold) g hg) N ((Fact.out : MiddleDomainPropertiesHold) g hg) (KM hz)
    fun D q hq e => e2.trans (hk ▸ hmK _ hz D q (hk ▸ hq) (hk ▸ e))
  exact ⟨⟨⟨far.1, fun D p hp e => by linarith [far.2 D p hp e]⟩, fun i κ h => by linarith [le_scaledLogNormRadius_of_inSector_of_isFarFromWalls N NB far h]⟩,
    mem_middleDomain_of_isFarFromWalls N NB far, ⟨by linarith [hS z hz .horizontalNeg], by linarith [hS z hz .horizontalDeck]⟩, by linarith [hS z hz .horizontalDeck],
    Or.inl (by linarith [hS z hz .horizontalNeg])⟩
instance instFactCompactGenericLocusInShallowRegion
    [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold]
    [Fact TruncatedHeightProperties] [Fact AdmissiblePushMonotone] : Fact CompactGenericLocusInShallowRegion := ⟨exists_fixedPoint⟩
end MonopoleEquations.BubbleGluing
