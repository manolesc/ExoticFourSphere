import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.BubblingCompactness.JetNormBasic
open scoped ContDiff
open Set
noncomputable section
namespace MonopoleEquations

theorem localConfigurationJetInequalities [Fact JetNormSqSecondDerivLowerBound] : LocalConfigurationJetInequalities := by
  intro r s V _ _ _ P τ hP
  have H := (Fact.out : JetNormSqSecondDerivLowerBound) r s V P τ hP
  choose C hC hJ using H
  refine ⟨fun k ε => if h : 0 < ε then C k ε h else 0, ?_⟩
  intro D N S κ hD hS hSU hκ hBg
  refine
    { frame_isSmoothOn := ⟨hS, hD.frame_isSmoothOn.contDiffOn.mono hSU, fun x hx => hD.frame_isSmoothOn.isInvertible x (hSU hx)⟩
      scale_nonneg := hκ
      contDiffOn := fun k => ((hJ k 1 one_pos D hD).1).mono hSU
      nonneg := fun k x _ => JetBoundInduction.jetNormSq_nonneg P D k x
      frameGradientSq_le := fun k _ x hx => ((hJ k 1 one_pos D hD).2 x (hSU hx)).1
      le_frameSumSecondDeriv := ?_ }
  intro k hk ε hε x hx t hκt hlow
  have hB := hBg x hx
  have ht : 0 ≤ t := hκ.trans hκt
  have hBt : D.BackgroundJetBound P τ (k + 3) x t :=
    JetBoundInduction.backgroundJetBound_mono_scale (JetBoundInduction.backgroundJetBound_mono_order hB.1 (by omega)) hκt
  have hJt : D.FieldJetBound P (k + 2) x t :=
    JetBoundInduction.fieldJetBound_of_jetNormSq_le ht (hB.2.trans hκt) fun n hn => hlow n (by omega)
  have := (((hJ k ε hε D hD).2 x (hSU hx)).2 t hBt hJt).1
  simpa only [dif_pos hε] using this

instance instFactLocalConfigurationJetInequalities [Fact JetNormSqSecondDerivLowerBound] : Fact LocalConfigurationJetInequalities := ⟨localConfigurationJetInequalities⟩

end MonopoleEquations
