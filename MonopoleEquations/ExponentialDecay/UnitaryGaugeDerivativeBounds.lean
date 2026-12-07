import MonopoleEquations.ExponentialDecay.SliceGaugeActionComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations GaugeTransformedComponentBounds
set_option synthInstance.maxHeartbeats 400000

theorem unitaryGaugeDerivBoundsTransfer_holds [Fact ExistsPointwiseUnitaryGauge] [Fact GaugeActionCoordFormulas] [Fact BifundamentalDoubletFirstRepKernel] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : UnitaryGaugeDerivBoundsTransfer := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hA, hB, k, hk, -, hkv⟩ := (Fact.out : ExistsPointwiseUnitaryGauge)
  have hGF : GaugeActionCoordFormulas := Fact.out
  have hKer : BifundamentalDoubletFirstRepKernel := Fact.out
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hku : ∀ v ∈ ball basePointSpinor (2 * δ₀), k v ∈ unitary (GaugeAmbientAlgebra 2 2) := fun v hv => (hkv v hv).1
  refine ⟨δ₀ / 2, by positivity, ⟨C₀, ?_⟩, ?_⟩
  · intro δ' hδ' hδ'δ v hv hn
    obtain ⟨g, hg, hs⟩ := hA δ' (by linarith) v hn
    have h1 := hB v g hg (inSlice_mono (by nlinarith) hv) (inSlice_mono (by nlinarith) hs)
    have e : bifundamentalDoubletFirstRep.groupAction g v = v := by rw [h1]; rfl
    rw [e] at hs
    exact hs.1
  intro j K
  obtain ⟨C, hC⟩ := exists_iteratedFDerivBoundedOn_gaugeAction hV hGF hk hku (r' := δ₀) (by linarith) j (algebraConversionNormBound * K)
  refine ⟨C, fun m U c h z hm hz hc hh hsl hK => ?_⟩
  have hhz : h z ∈ unitary (GaugeAmbientAlgebra 2 2) := hh.mem_unitary z hz
  have hu : star (h z) ∈ unitary (GaugeAmbientAlgebra 2 2) := Unitary.star_mem hhz
  obtain ⟨hc1, -, -, hz1⟩ := hGF m U hm h hh c hc
  have huG : IsSmoothUnitaryGauge U (fun _ => star (h z)) := ⟨contDiffOn_const, fun _ _ => hu⟩
  obtain ⟨hc2, -, -, hz2⟩ := hGF m U hm (fun _ => star (h z)) huG (planarGaugeAction m h c) hc1
  have hphc2 : ∀ x ∈ U, spinorField (planarGaugeAction m (fun _ => star (h z)) (planarGaugeAction m h c)) x =
      bifundamentalDoubletFirstRep.groupAction (star (h z) * h x) (spinorField c x) := by
    intro x hx
    rw [(hz2 x hx).2.2.2.2.1, (hz1 x hx).2.2.2.2.1, hV.groupAction_mul]
    rfl
  have hzz : spinorField (planarGaugeAction m (fun _ => star (h z)) (planarGaugeAction m h c)) z = spinorField c z := by
    rw [hphc2 z hz, Unitary.star_mul_self_of_mem hhz, hV.groupAction_one]
    rfl
  have hbA : (0 : ℝ) ≤ algebraConversionNormBound := le_trans zero_le_one (le_max_right _ _)
  have hK2 : IteratedFDerivBoundedOn (j + 1) (algebraConversionNormBound * K) (PlanarFieldEquations.coordComponents m (planarGaugeAction m (fun _ => star (h z)) (planarGaugeAction m h c))) {z} := by
    intro i hi x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hcz : ContDiffAt ℝ ∞ (PlanarFieldEquations.coordComponents m (planarGaugeAction m h c)) z :=
      (contDiffOn_coordComponents hm hc1).contDiffAt (hm.isOpen.mem_nhds hz)
    have hev : PlanarFieldEquations.coordComponents m (planarGaugeAction m (fun _ => star (h z)) (planarGaugeAction m h c)) =ᶠ[𝓝 z]
        fun x => constantGaugeAction (star (h z)) (PlanarFieldEquations.coordComponents m (planarGaugeAction m h c) x) :=
      Filter.eventuallyEq_of_mem (hm.isOpen.mem_nhds hz) fun x hx => coordComponents_gaugeAction_const hGF hm hu hc1 hx
    exact (norm_iteratedFDeriv_le_of_eventuallyEq_comp _ hcz hev i).trans
      (mul_le_mul (norm_constantGaugeAction_le hV hu) (hK i hi z rfl) (norm_nonneg _) hbA)
  have hsz : spinorField (planarGaugeAction m (fun _ => star (h z)) (planarGaugeAction m h c)) z ∈ closedBall basePointSpinor δ₀ := by
    rw [mem_closedBall, dist_eq_norm, hzz]
    linarith [(hsl z hz).1]
  have hC3 := hC m U _ z hm hz hc2 hsz hK2
  suffices hev : PlanarFieldEquations.coordComponents m c =ᶠ[𝓝 z] PlanarFieldEquations.coordComponents m (planarGaugeAction m
      (fun x => k (spinorField (planarGaugeAction m (fun _ => star (h z)) (planarGaugeAction m h c)) x))
      (planarGaugeAction m (fun _ => star (h z)) (planarGaugeAction m h c))) by
    intro i hi x hx
    rw [Set.mem_singleton_iff.1 hx, (hev.iteratedFDeriv ℝ i).eq_of_nhds]
    exact hC3 i hi z rfl
  have huhG : IsSmoothUnitaryGauge U ((fun _ => star (h z)) * h) :=
    ⟨contDiffOn_const.mul hh.contDiffOn, fun x hx => (unitary (GaugeAmbientAlgebra 2 2)).mul_mem hu (hh.mem_unitary x hx)⟩
  refine coordComponents_eventuallyEq_gaugeAction_of_inSlice hV hGF hKer hδ₀ hC₀ hB hk hkv hm hz hc hc2 huhG hsl (fun x hx => ?_) hzz
  obtain ⟨-, hcomp, -⟩ := hGF m U hm (fun _ => star (h z)) huG c hc
  exact (hcomp h hh x hx).symm

instance instFactUnitBound
    [Fact ExistsPointwiseUnitaryGauge] [Fact GaugeActionCoordFormulas] [Fact BifundamentalDoubletFirstRepKernel] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact UnitaryGaugeDerivBoundsTransfer := ⟨unitaryGaugeDerivBoundsTransfer_holds⟩

end MonopoleEquations
