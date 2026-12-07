import FourManifoldQuotient.CellHolonomy.HalfCirclePaths

namespace FourManifoldQuotient

open GenericLocusHolonomy

theorem holonomyAdmitsStandardGauge_holds [Fact HolonomyHasStandardGauge] : HolonomyAdmitsStandardGauge := by
  refine ⟨⟨coordChangeMap, fun p => rfl⟩, inferInstance, fun G _ K => ?_⟩
  obtain ⟨g0, v, hstd⟩ := (Fact.out : HolonomyHasStandardGauge) G (K.comap coordChangeMap)
  exact ⟨holonomyGauge K g0, v, ⟨fun f hf => isStandardGauge_comap_gaugeTransform K g0 v hstd f hf, first_mul_twistThreeFour_eq_one K g0 v hstd,
    fun p q γ => gaugeTransform_mem_vertexSubgroup K g0 v hstd γ⟩⟩

instance instFactHolonomyAdmitsStandardGauge [Fact HolonomyHasStandardGauge] : Fact HolonomyAdmitsStandardGauge := ⟨holonomyAdmitsStandardGauge_holds⟩

end FourManifoldQuotient
