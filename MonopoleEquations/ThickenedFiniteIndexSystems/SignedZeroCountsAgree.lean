import MonopoleEquations.ThickenedFiniteIndexSystems.LinearPerturbationZeroCount
noncomputable section
namespace MonopoleEquations
open LinearPerturbationZeroCount

theorem signedZeroCountsAgree [Fact ThickenedModelDerivDetSign] [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated] [Fact SignedZeroCountEqSumSigns]
    [Fact OperationsPreserveAdmissibility] [Fact KernelSectionCalculus] : SignedZeroCountsAgree := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR D W K cen ψ fr hK hA
    O τ χ σ h a O' hτ hcut ho hinv hOO hZ hF hreg
  exact perturb_signedZeroCount_eq_linearPerturbationAt hR hA h𝒢 hΘ hK h hτ hcut hOO ho hinv hZ hF hreg

instance instFactSignedZeroCountsAgree
    [Fact ThickenedModelDerivDetSign] [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated] [Fact SignedZeroCountEqSumSigns]
    [Fact OperationsPreserveAdmissibility] [Fact KernelSectionCalculus] : Fact SignedZeroCountsAgree :=
  ⟨signedZeroCountsAgree⟩

end MonopoleEquations
