import MonopoleEquations.RadialAndCylinderGauges.ScaledDerivBigOComp
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations ScaledIteratedDerivativeBounds

theorem scaledDerivBigOCalculus : ScaledDerivBigOCalculus := by
  intro A _ _ _ A' _ _ _ A'' _ _ _ ρ hρ
  exact ⟨fun a a' f h => ⟨fun ha => scaledDerivBigONearOrigin_mono_exponent h ha, fun ρ' _ hle => scaledDerivBigONearOrigin_mono_radius h hle, scaledDerivBigONearOrigin_derivAlongReal h, scaledDerivBigONearOrigin_derivAlongImag h,
      fun g hg => scaledDerivBigONearOrigin_congr h hg, fun g hg => scaledDerivBigONearOrigin_add h hg, fun L => scaledDerivBigONearOrigin_continuousLinearMap h L,
      fun L g hg => scaledDerivBigONearOrigin_bilinear h hg L, fun g hg => scaledDerivBigONearOrigin_prod h hg, exists_norm_le_mul_rpow_of_scaledDerivBigONearOrigin h,
      fun hf j => exists_scaledDerivBound_of_scaledDerivBigONearOrigin hρ h hf j⟩,
    fun a f hf hB hρ1 => scaledDerivBigONearOrigin_of_scaledDerivBound hf hB hρ1,
    fun a f hf hb h1 h2 => scaledDerivBigONearOrigin_of_norm_le_of_partialDerivs hf hb h1 h2,
    fun f hf => scaledDerivBigONearOrigin_zero_and_one_sub_of_contDiffOn hρ hf,
    fun b => scaledDerivBigONearOrigin_norm_rpow hρ b, scaledDerivBigONearOrigin_one_re hρ, scaledDerivBigONearOrigin_one_im hρ,
    fun G O c a f hO hG hc ha h => exists_scaledDerivBigONearOrigin_comp_sub hρ G O c a f hO hG hc ha h⟩

instance instFactScaledDerivBigOCalculus : Fact ScaledDerivBigOCalculus := ⟨scaledDerivBigOCalculus⟩

end MonopoleEquations
