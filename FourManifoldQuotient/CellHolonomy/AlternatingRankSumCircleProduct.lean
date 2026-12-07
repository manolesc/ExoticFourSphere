import FourManifoldQuotient.CellHolonomy.AlternatingRankSumOpenUnion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible

open scoped ContinuousMap
open CategoryTheory Set ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.HomologyAndMappingTori Real

noncomputable section

namespace FourManifoldQuotient

namespace ArgPreimageHomology

theorem arg_mem_Ioc (z : Circle) : Complex.arg (z : ℂ) ∈ Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

theorem arg_exp_pi : Complex.arg (Circle.exp π : ℂ) = π :=
  Circle.arg_exp (by linarith [pi_pos]) le_rfl

theorem arg_mem_Ioo_iff_ne_exp_pi (z : Circle) : Complex.arg (z : ℂ) ∈ Ioo (-π) π ↔ z ≠ Circle.exp π := by
  have := arg_mem_Ioc z
  constructor
  · rintro h rfl; rw [arg_exp_pi] at h; exact lt_irrefl _ h.2
  · intro hne
    exact ⟨this.1, lt_of_le_of_ne this.2 fun h => hne (Circle.arg_eq_arg.1 (h.trans arg_exp_pi.symm))⟩

theorem continuousAt_arg_of_mem_Ioo {z : Circle} (hz : Complex.arg (z : ℂ) ∈ Ioo (-π) π) :
    ContinuousAt (fun w : Circle => Complex.arg (w : ℂ)) z :=
  (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨ne_of_lt hz.2, Circle.coe_ne_zero z⟩)).comp
    continuous_subtype_val.continuousAt

section

variable {Y : Type} [TopologicalSpace Y] (φ : C(ℝ × Y, Y)) (ψ : C(Y, Circle))
  (h0 : ∀ y, φ (0, y) = y) (hadd : ∀ s t y, φ (s + t, y) = φ (s, φ (t, y)))
  (hψ : ∀ s y, ψ (φ (s, y)) = Circle.exp s * ψ y)

def argPreimage (S : Set ℝ) : Set Y := {y | Complex.arg (ψ y : ℂ) ∈ S}

variable {ψ} in
theorem continuous_arg_argPreimage {S : Set ℝ} (hS : S ⊆ Ioo (-π) π) :
    Continuous (fun y : argPreimage ψ S => Complex.arg (ψ y.1 : ℂ)) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  exact ContinuousAt.comp (x := y) (f := fun y : argPreimage ψ S => ψ y.1) (continuousAt_arg_of_mem_Ioo (hS y.2))
    (show Continuous (fun y : argPreimage ψ S => ψ y.1) from ψ.continuous.comp continuous_subtype_val).continuousAt

variable {ψ} in
theorem isOpen_argPreimage {S : Set ℝ} (hSo : IsOpen S) (hS : S ⊆ Ioo (-π) π) : IsOpen (argPreimage ψ S) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hc : ContinuousAt (fun y => Complex.arg (ψ y : ℂ)) y :=
    (continuousAt_arg_of_mem_Ioo (hS hy)).comp ψ.continuous.continuousAt
  exact hc.preimage_mem_nhds (hSo.mem_nhds hy)

include h0 hadd in
theorem flow_neg_flow_apply (t : ℝ) (y : Y) : φ (-t, φ (t, y)) = y := by
  rw [← hadd, neg_add_cancel, h0]

include h0 hadd in
theorem flow_flow_neg_apply (t : ℝ) (y : Y) : φ (t, φ (-t, y)) = y := by
  rw [← hadd, add_neg_cancel, h0]

include hψ in
theorem map_flow_neg_arg_eq_one (y : Y) : ψ (φ (-Complex.arg (ψ y : ℂ), y)) = 1 := by
  rw [hψ, Circle.exp_neg, Circle.exp_arg, inv_mul_cancel]

include hψ in
theorem arg_map_flow_of_mem_fiber_one {S : Set ℝ} (hS : S ⊆ Ioo (-π) π) (f : ↥(ψ ⁻¹' {1})) (t : S) :
    Complex.arg (ψ (φ (t.1, f.1)) : ℂ) = t.1 := by
  have hf : ψ f.1 = 1 := f.2
  rw [hψ, hf, mul_one, Circle.arg_exp (hS t.2).1 (hS t.2).2.le]

include h0 hadd hψ in
def argPreimageHomeomorphProd {S : Set ℝ} (hS : S ⊆ Ioo (-π) π) : ↥(argPreimage ψ S) ≃ₜ ↥(ψ ⁻¹' {1}) × S where
  toFun y := (⟨φ (-Complex.arg (ψ y.1 : ℂ), y.1), map_flow_neg_arg_eq_one φ ψ hψ y.1⟩, ⟨Complex.arg (ψ y.1 : ℂ), y.2⟩)
  invFun p := ⟨φ (p.2.1, p.1.1), by
    show Complex.arg (ψ (φ (p.2.1, p.1.1)) : ℂ) ∈ S
    rw [arg_map_flow_of_mem_fiber_one φ ψ hψ hS p.1 p.2]; exact p.2.2⟩
  left_inv y := by
    apply Subtype.ext
    exact flow_flow_neg_apply φ h0 hadd _ _
  right_inv p := by
    have ha := arg_map_flow_of_mem_fiber_one φ ψ hψ hS p.1 p.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show φ (-Complex.arg (ψ (φ (p.2.1, p.1.1)) : ℂ), φ (p.2.1, p.1.1)) = p.1.1
      rw [ha]; exact flow_neg_flow_apply φ h0 hadd _ _
    · exact ha
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk (continuous_arg_argPreimage hS) _)
    exact φ.continuous.comp ((continuous_arg_argPreimage hS).neg.prodMk continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact φ.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))

end

end ArgPreimageHomology

namespace ArgPreimageHomology

section

variable {Y : Type} [TopologicalSpace Y] (φ : C(ℝ × Y, Y)) (ψ : C(Y, Circle))
  (h0 : ∀ y, φ (0, y) = y) (hadd : ∀ s t y, φ (s + t, y) = φ (s, φ (t, y)))
  (hψ : ∀ s y, ψ (φ (s, y)) = Circle.exp s * ψ y)

include h0 hadd hψ in
theorem hasAlternatingRankSum_argPreimage_Ioo {c : ℤ} (hF : HasAlternatingRankSum ↥(ψ ⁻¹' {1}) c) {a b : ℝ} (hab : a < b) (ha : -π ≤ a) (hb : b ≤ π) :
    HasAlternatingRankSum ↥(argPreimage ψ (Ioo a b)) c := by
  have hS : Ioo a b ⊆ Ioo (-π) π := Ioo_subset_Ioo ha hb
  have : ContractibleSpace ↥(Ioo a b) := (convex_Ioo a b).contractibleSpace (nonempty_Ioo.2 hab)
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ↥(Ioo a b)
  let e1 : ContinuousMap.HomotopyEquiv (↥(ψ ⁻¹' {1}) × ↥(Ioo a b)) ↥(ψ ⁻¹' {1}) :=
    ((ContinuousMap.HomotopyEquiv.refl _).prodCongr e).trans (Homeomorph.prodPUnit _).toHomotopyEquiv
  exact hasAlternatingRankSum_of_homeomorph (argPreimageHomeomorphProd φ ψ h0 hadd hψ hS).symm (hasAlternatingRankSum_of_homotopyEquiv e1.symm hF)

end

end ArgPreimageHomology

open ArgPreimageHomology in
theorem alternatingRankSumZeroOfCircleFlow_holds : AlternatingRankSumZeroOfCircleFlow := by
  intro Y _ φ ψ h0 hadd hψ hF
  obtain ⟨c, hc⟩ := alternatingRankSumBasicProperties_holds.1 _ hF
  let w : Circle := Circle.exp π
  let ψ2 : C(Y, Circle) := ⟨fun y => w * ψ y, continuous_const.mul ψ.continuous⟩
  have hψ2 : ∀ s y, ψ2 (φ (s, y)) = Circle.exp s * ψ2 y := fun s y => by
    show w * ψ (φ (s, y)) = Circle.exp s * (w * ψ y)
    rw [hψ, mul_left_comm]
  let eF : ↥(ψ2 ⁻¹' {1}) ≃ₜ ↥(ψ ⁻¹' {1}) :=
    { toFun := fun y => ⟨φ (π, y.1), by
        show ψ (φ (π, y.1)) = 1
        have hy : w * ψ y.1 = 1 := y.2
        rw [hψ]; exact hy⟩
      invFun := fun y => ⟨φ (-π, y.1), by
        show w * ψ (φ (-π, y.1)) = 1
        have hy : ψ y.1 = 1 := y.2
        rw [hψ, hy, mul_one, Circle.exp_neg, mul_inv_cancel]⟩
      left_inv := fun y => Subtype.ext (flow_neg_flow_apply φ h0 hadd _ _)
      right_inv := fun y => Subtype.ext (flow_flow_neg_apply φ h0 hadd _ _)
      continuous_toFun := continuous_induced_rng.2 (φ.continuous.comp (continuous_const.prodMk continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.2 (φ.continuous.comp (continuous_const.prodMk continuous_subtype_val)) }
  have hc2 : HasAlternatingRankSum ↥(ψ2 ⁻¹' {1}) c := hasAlternatingRankSum_of_homeomorph eF.symm hc
  have pp : -π < π := by linarith [pi_pos]
  have hU := hasAlternatingRankSum_argPreimage_Ioo φ ψ h0 hadd hψ hc pp le_rfl le_rfl
  have hV := hasAlternatingRankSum_argPreimage_Ioo φ ψ2 h0 hadd hψ2 hc2 pp le_rfl le_rfl
  have hP := hasAlternatingRankSum_argPreimage_Ioo φ ψ h0 hadd hψ hc (a := 0) (b := π) pi_pos (by linarith [pi_pos]) le_rfl
  have hN := hasAlternatingRankSum_argPreimage_Ioo φ ψ h0 hadd hψ hc (a := -π) (b := 0) (by linarith [pi_pos]) le_rfl (by linarith [pi_pos])
  have oU : IsOpen (argPreimage ψ (Ioo (-π) π)) := isOpen_argPreimage isOpen_Ioo subset_rfl
  have oV : IsOpen (argPreimage ψ2 (Ioo (-π) π)) := isOpen_argPreimage isOpen_Ioo subset_rfl
  have oP : IsOpen (argPreimage ψ (Ioo 0 π)) := isOpen_argPreimage isOpen_Ioo (Ioo_subset_Ioo (by linarith [pi_pos]) le_rfl)
  have oN : IsOpen (argPreimage ψ (Ioo (-π) 0)) := isOpen_argPreimage isOpen_Ioo (Ioo_subset_Ioo le_rfl (by linarith [pi_pos]))
  have memU : ∀ y, y ∈ argPreimage ψ (Ioo (-π) π) ↔ ψ y ≠ w := fun y => arg_mem_Ioo_iff_ne_exp_pi (ψ y)
  have memV : ∀ y, y ∈ argPreimage ψ2 (Ioo (-π) π) ↔ ψ y ≠ 1 := fun y => (arg_mem_Ioo_iff_ne_exp_pi (ψ2 y)).trans (by
    show w * ψ y ≠ w ↔ ψ y ≠ 1
    rw [Ne, Ne, mul_eq_left])
  have hUV : argPreimage ψ (Ioo (-π) π) ∪ argPreimage ψ2 (Ioo (-π) π) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases h : ψ y = w
    · right; rw [memV, h]; exact Circle.exp_pi_ne_one
    · left; exact (memU y).2 h
  have hI : argPreimage ψ (Ioo (-π) π) ∩ argPreimage ψ2 (Ioo (-π) π) = argPreimage ψ (Ioo 0 π) ∪ argPreimage ψ (Ioo (-π) 0) := by
    ext y
    show (y ∈ argPreimage ψ (Ioo (-π) π) ∧ y ∈ argPreimage ψ2 (Ioo (-π) π)) ↔
      (Complex.arg (ψ y : ℂ) ∈ Ioo 0 π ∨ Complex.arg (ψ y : ℂ) ∈ Ioo (-π) 0)
    have h1 := arg_mem_Ioc (ψ y)
    have h2 : ψ y = w ↔ Complex.arg (ψ y : ℂ) = π :=
      ⟨fun h => h ▸ arg_exp_pi, fun h => Circle.arg_eq_arg.1 (h.trans arg_exp_pi.symm)⟩
    have h3 : ψ y = 1 ↔ Complex.arg (ψ y : ℂ) = 0 := Circle.arg_eq_zero.symm
    rw [memU, memV, Ne, Ne, h2, h3]
    simp only [mem_Ioo]
    constructor
    · rintro ⟨ha, hb⟩
      rcases lt_or_gt_of_ne hb with h | h
      · right; exact ⟨h1.1, h⟩
      · left; exact ⟨h, lt_of_le_of_ne h1.2 ha⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨ne_of_lt hb, ne_of_gt ha⟩
      · exact ⟨fun h => by linarith [pi_pos], ne_of_lt hb⟩
  have hPN : IsEmpty ↥(argPreimage ψ (Ioo 0 π) ∩ argPreimage ψ (Ioo (-π) 0)) := ⟨fun y => by
    have h1 : Complex.arg (ψ y.1 : ℂ) ∈ Ioo 0 π := y.2.1
    have h2 : Complex.arg (ψ y.1 : ℂ) ∈ Ioo (-π) 0 := y.2.2
    linarith [h1.1, h2.2]⟩
  have hPNc := (alternatingRankSumOpenUnionFormula_holds Y _ _ oP oN).1 c c 0 hP hN hasAlternatingRankSum_of_isEmpty
  have hUVi : HasAlternatingRankSum ↥(argPreimage ψ (Ioo (-π) π) ∩ argPreimage ψ2 (Ioo (-π) π)) (c + c - 0) :=
    hasAlternatingRankSum_of_homeomorph (Homeomorph.setCongr hI).symm hPNc
  have hY := (alternatingRankSumOpenUnionFormula_holds Y _ _ oU oV).1 c c _ hU hV hUVi
  have h00 : c + c - (c + c - 0) = 0 := by ring
  rw [h00] at hY
  exact hasAlternatingRankSum_of_homeomorph ((Homeomorph.setCongr hUV).trans (Homeomorph.Set.univ Y)) hY

open ArgPreimageHomology in
theorem alternatingRankSumProdCircleZero_holds : AlternatingRankSumProdCircleZero := by
  intro V _ h
  have hV : HasFiniteHomology V := by
    rcases h with h | ⟨d, hd⟩
    · exact h
    · let i : TopCat.of V ⟶ TopCat.of (V × Circle) :=
        TopCat.ofHom ⟨fun v => (v, 1), continuous_id.prodMk continuous_const⟩
      let r : TopCat.of (V × Circle) ⟶ TopCat.of V := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
      have hir : i ≫ r = 𝟙 _ := by ext; rfl
      have hk : ∀ k, Function.Surjective (singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) r k).hom ∧
          Function.Injective (singularHomologyMap (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i k).hom :=
        fun k => surjective_and_injective_of_comp_eq_id _ _ (by rw [← singularHomologyMap_comp, hir, singularHomologyMap_id])
      refine ⟨d, ⟨fun k => ?_, fun k hk' => ?_⟩⟩
      · have := hd.module_finite k; exact Module.Finite.of_surjective _ (hk k).1
      · have := hd.subsingleton_of_lt k hk'; exact (hk k).2.subsingleton
  refine ⟨?_, hV⟩
  let φ : C(ℝ × (V × Circle), V × Circle) :=
    ⟨fun p => (p.2.1, Circle.exp p.1 * p.2.2),
      (continuous_fst.comp continuous_snd).prodMk
        ((Circle.exp.continuous.comp continuous_fst).mul (continuous_snd.comp continuous_snd))⟩
  let ψ : C(V × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  refine alternatingRankSumZeroOfCircleFlow_holds (V × Circle) φ ψ (fun y => ?_) (fun s t y => ?_) (fun s y => rfl) ?_
  · show (y.1, Circle.exp 0 * y.2) = y
    rw [Circle.exp_zero, one_mul]
  · show (y.1, Circle.exp (s + t) * y.2) = (y.1, Circle.exp s * (Circle.exp t * y.2))
    rw [Circle.exp_add, mul_assoc]
  · let e : V ≃ₜ ↥(ψ ⁻¹' {1}) :=
      { toFun := fun v => ⟨(v, 1), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun v => rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl (p.2 : p.1.2 = 1).symm)
        continuous_toFun := continuous_induced_rng.2 (continuous_id.prodMk continuous_const)
        continuous_invFun := continuous_fst.comp continuous_subtype_val }
    exact hasFiniteHomology_of_homeomorph e hV

instance instFactAlternatingRankSumProdCircleZero : Fact AlternatingRankSumProdCircleZero := ⟨alternatingRankSumProdCircleZero_holds⟩

end FourManifoldQuotient
