import SelmerRank.HigherBetaCoordinates
import SelmerRank.HigherBodySupport
import SelmerRank.HigherArchTransfer

/-! Recover the actual diagonal beta actions from the corrected
determinant-one lifts, in span and congruence order. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Matrix Filter
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HigherWeilLattice CubicWeilFinite WeilPairAction WeilPairAdmissible
variable {K : Type} [Field K] [NumberField K]
local instance ch (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction

theorem beta_diagonalFour (q : Class K) (v : FinitePrime K) :
    ∃ a : Fin 2 → (LocalField v)ˣ, ∃ b : Fin 4 → (LocalField v)ˣ,
      ((diagonalLift (chosen q)).2 v)⁻¹.val.1 = CubicWeilFinite.diag a ∧
      ((diagonalLift (chosen q)).2 v)⁻¹.val.2 = CubicWeilFinite.diag b := by
  let i := chosen q
  let u := character ((diagonalPair i).2 v)
  let a := canonical (HigherWeilClasses.A i.1) v
  let b := canonical (HigherWeilClasses.A i.2) v
  let z := fun j : Fin 2 => if j = 0 then u else 1
  refine ⟨fun j => a j * z j,b,?_⟩
  rw [Subgroup.coe_inv,diagonalLift_val,_root_.mul_inv_rev,inv_inv]
  change (CubicWeilFinite.diag a * QuadricWeilGroup.diag u = _) ∧
    (CubicWeilFinite.diag b * 1 = _)
  refine ⟨?_,mul_one _⟩
  apply Units.ext
  rw [Units.val_mul,CubicWeilFinite.diag_val,QuadricWeilGroup.diag_val,diagonal_mul_diagonal,
    CubicWeilFinite.diag_val]
  exact congrArg diagonal (funext fun j => by simp [z]; split_ifs <;> rfl)

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction

theorem beta_diagonalFive (q : Class K) (v : FinitePrime K) :
    ∃ a b : Fin 5 → (LocalField v)ˣ,
      ((diagonalLift (chosen q)).2 v)⁻¹.val.2 = CubicWeilFinite.diag a ∧
      ((diagonalLift (chosen q)).2 v)⁻¹.val.1 = CubicWeilFinite.diag b := by
  let i := chosen q
  let u := character ((diagonalPair i).2 v)
  let a := canonical (HigherWeilClasses.A i.2) v
  let b := canonical (HigherWeilClasses.A i.1) v
  let z := fun j : Fin 5 => if j = 0 then u else 1
  refine ⟨fun j => a j * z j,b,?_⟩
  rw [Subgroup.coe_inv,diagonalLift_val,_root_.mul_inv_rev,inv_inv]
  change (CubicWeilFinite.diag a * PfaffianWeilGroup.diag u = _) ∧
    (CubicWeilFinite.diag b * 1 = _)
  refine ⟨?_,mul_one _⟩
  apply Units.ext
  rw [Units.val_mul,CubicWeilFinite.diag_val,PfaffianWeilGroup.diag_val,diagonal_mul_diagonal,
    CubicWeilFinite.diag_val]
  exact congrArg diagonal (funext fun j => by simp [z]; split_ifs <;> rfl)

end Five

section Four
open QuadricWeilGroup QuadricWeilBeta QuadricAdelicAction
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction

theorem actual_four (q : Class K) :
    ∃ t : Data 20 K, (∀ᶠ v in cofinite, t v = 1) ∧ (∀ v, ∏ i, t v i = 1) ∧
      ∀ v (x : Fin 20 → LocalField v), beta q v • x = twist t v x := by
  choose a b ha hb using beta_diagonalFour q
  let t : Data 20 K := fun v => quadWeight (a v) (b v)
  have h (v : FinitePrime K) (x : Fin 20 → LocalField v) : beta q v • x = twist t v x := by
    let u := (diagonalLift (chosen q)).2 v
    rw [beta_val,show project u = (project u⁻¹)⁻¹ by rw [map_inv,inv_inv],smul_project,
      ha,hb,CubicWeilFinite.diag_val,CubicWeilFinite.diag_val]
    funext i
    rw [quadricVectorTransform_diagonal,twist_apply]
    simp only [t,quadWeight,Units.val_mul]
    ring
  refine ⟨t,?_,?_,h⟩
  · filter_upwards [beta_cofinite (K:=K)] with v hv
    funext i
    apply Units.ext
    have he := congrFun (h v (fun _ => 1)) i
    rw [hv,one_smul,twist_apply,one_mul] at he
    exact he.symm
  · intro v
    let u := (diagonalLift (chosen q)).2 v
    have he : u⁻¹.val.1.val.det * u⁻¹.val.2.val.det ^ 1 = 1 := (four _).character u⁻¹
    rw [pow_one,ha,hb,CubicWeilFinite.diag_val,CubicWeilFinite.diag_val,det_diagonal,det_diagonal] at he
    rw [show t v = quadWeight (a v) (b v) from rfl,prod_quad]
    apply Units.ext
    change (Units.coeHom (LocalField v) (((∏ i, a v i) * ∏ i, b v i)^10)) = 1
    rw [map_pow,map_mul]
    change (↑(∏ i, a v i) * ↑(∏ i, b v i)) ^ 10 = (1:LocalField v)
    have hs (m : ℕ) (z : Fin m → (LocalField v)ˣ) :
        (∏ j, z j).val = ∏ j, (z j).val := map_prod (Units.coeHom _) _ _
    rw [hs,hs,he,one_pow]

end Four

section Five
open PfaffianWeilGroup PfaffianWeilBeta PfaffianAdelicAction
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction

theorem actual_five (q : Class K) :
    ∃ t : Data 50 K, (∀ᶠ v in cofinite, t v = 1) ∧ (∀ v, ∏ i, t v i = 1) ∧
      ∀ v (x : Fin 50 → LocalField v), beta q v • x = twist t v x := by
  choose a b ha hb using beta_diagonalFive q
  let t : Data 50 K := fun v => pfWeight (a v) (b v)
  have h (v : FinitePrime K) (x : Fin 50 → LocalField v) : beta q v • x = twist t v x := by
    let u := (diagonalLift (chosen q)).2 v
    rw [beta_val,show project u = (project u⁻¹)⁻¹ by rw [map_inv,inv_inv],smul_project,
      ha,hb,CubicWeilFinite.diag_val,CubicWeilFinite.diag_val]
    funext i
    rw [pfaffianVectorTransform_diagonal,twist_apply]
    simp only [t,pfWeight,Units.val_mul]
    ring
  refine ⟨t,?_,?_,h⟩
  · filter_upwards [beta_cofinite (K:=K)] with v hv
    funext i
    apply Units.ext
    have he := congrFun (h v (fun _ => 1)) i
    rw [hv,one_smul,twist_apply,one_mul] at he
    exact he.symm
  · intro v
    let u := (diagonalLift (chosen q)).2 v
    have he : u⁻¹.val.2.val.det * u⁻¹.val.1.val.det ^ 2 = 1 := (five _).character u⁻¹
    rw [ha,hb,CubicWeilFinite.diag_val,CubicWeilFinite.diag_val,det_diagonal,det_diagonal] at he
    rw [show t v = pfWeight (a v) (b v) from rfl,prod_pf]
    apply Units.ext
    change (Units.coeHom (LocalField v) (((∏ i, a v i) * (∏ i, b v i)^2)^10)) = 1
    rw [map_pow,map_mul,map_pow]
    change (↑(∏ i, a v i) * ↑(∏ i, b v i)^2) ^ 10 = (1:LocalField v)
    have hs (m : ℕ) (z : Fin m → (LocalField v)ˣ) :
        (∏ j, z j).val = ∏ j, (z j).val := map_prod (Units.coeHom _) _ _
    rw [hs,hs,he,one_pow]

end Five

section Four
open QuadricWeilBeta
attribute [local instance] QuadricAdelicAction.action QuadricAdelicAction.adelicAction

theorem latticeFour (q : Class K) :
    ∃ (t : Data 20 K) (I : CubicWeilFinite.Ideals 20 K), (∀ᶠ v in cofinite, t v = 1) ∧
      (∀ v (x : Fin 20 → LocalField v), beta q v • x = twist t v x) ∧
      (∀ x : Fin 20 → K, HigherSiegel.integralFour q x ↔
        (fun i => mixedEmbedding K (x i)) ∈ lattice I) ∧
      ZLattice.covolume (lattice I) = ZLattice.covolume (mixedEmbedding.integerLattice K)^20 := by
  obtain ⟨t,ht,hd,h⟩ := actual_four q
  obtain ⟨I,hi,hv⟩ := lattice_exists t ht hd
  refine ⟨t,I,ht,h,fun x => ?_,hv⟩
  rw [←hi]
  exact forall_congr' fun v => by
    change localVectorIntegral v (beta q v • model x v) ↔ _
    rw [h,model]

end Four

section Five
open PfaffianWeilBeta
attribute [local instance] PfaffianAdelicAction.action PfaffianAdelicAction.adelicAction

theorem latticeFive (q : Class K) :
    ∃ (t : Data 50 K) (I : CubicWeilFinite.Ideals 50 K), (∀ᶠ v in cofinite, t v = 1) ∧
      (∀ v (x : Fin 50 → LocalField v), beta q v • x = twist t v x) ∧
      (∀ x : Fin 50 → K, HigherSiegel.integralFive q x ↔
        (fun i => mixedEmbedding K (x i)) ∈ lattice I) ∧
      ZLattice.covolume (lattice I) = ZLattice.covolume (mixedEmbedding.integerLattice K)^50 := by
  obtain ⟨t,ht,hd,h⟩ := actual_five q
  obtain ⟨I,hi,hv⟩ := lattice_exists t ht hd
  refine ⟨t,I,ht,h,fun x => ?_,hv⟩
  rw [←hi]
  exact forall_congr' fun v => by
    change localVectorIntegral v (beta q v • model x v) ↔ _
    rw [h,model]

end Five

end SelmerRank.HigherRecord
