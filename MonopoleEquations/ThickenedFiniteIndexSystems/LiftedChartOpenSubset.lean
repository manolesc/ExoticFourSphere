import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening

noncomputable section
namespace MonopoleEquations

theorem isLiftedChartOfOpenSubset : IsLiftedChartOfOpenSubset := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 _ n V V' ψ h hO hsub
  exact
    { isOpen := hO
      contDiffOn := h.contDiffOn.mono hsub
      mem_zeroSet := fun v hv => h.mem_zeroSet v (hsub hv)
      injOn_toOrbitSpace := h.injOn_toOrbitSpace.mono hsub
      exists_isOpen_image_eq_inter := fun O hOV hOo => h.exists_isOpen_image_eq_inter O (hOV.trans hsub) hOo
      isBasis_fibreDeriv := fun v hv => h.isBasis_fibreDeriv v (hsub hv) }

instance instFactIsLiftedChartOfOpenSubset : Fact IsLiftedChartOfOpenSubset := ⟨isLiftedChartOfOpenSubset⟩

end MonopoleEquations
