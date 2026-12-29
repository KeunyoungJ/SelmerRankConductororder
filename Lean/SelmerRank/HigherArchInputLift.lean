import SelmerRank.HigherArchInputMap
import SelmerRank.HigherArchHaarFour
import SelmerRank.HigherArchHaarFive

/-! The actual lifted matrix pairs have the determinant and central
coordinates of the two-torus chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Matrix Filter Topology Set
open scoped Classical NumberField ENNReal NNReal MatrixGroups
namespace SelmerRank.HigherSiegel
open QuarticPoint QuarticArchChart HigherWeilDerivative
attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel completionProper
  completionCharZero mixedPlaceVolume_haar
variable {F : Type} [Field F] {K : Type} [Field K] [NumberField K]

theorem entry_scalar {m : ℕ} (a : Fˣ) (g : GL (Fin m) F) :
    (g * GeneralLinearGroup.scalar (Fin m) a).val = (a:F) • g.val := by
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,←Matrix.smul_one_eq_diagonal,
    Matrix.mul_smul,mul_one]

open QuadricIntegralChart QuadricIntegralGroup QuadricWeilOperator in
theorem lift_entries_four (a b : Fˣ) (t : Fin 18 → F) (h : QuadricIntegralChart.Valid t) :
    let y := QuadricIntegralGroup.split a * (correct (pair t h) * central b).val
    y.1.val = ((b:F)⁻¹)^2 • (diagonal (fun i => if i.val = 0 then (a:F) * (den t)⁻¹ else 1) * A t) ∧
    y.2.val = (b:F) • B t := by
  let u := (character (pair t h))⁻¹
  have hu : (u:F) = (den t)⁻¹ := by
    rw [Units.val_inv_eq_inv_val]
    change ((GeneralLinearGroup.det (pair t h).1 ^ 1 * GeneralLinearGroup.det (pair t h).2 : Fˣ).val)⁻¹ = _
    rw [pow_one]
    rfl
  change (diag a * ((diag u * (pair t h).1) * GeneralLinearGroup.scalar (Fin 2) (b^(-2:ℤ)))).val = _ ∧
    ((1:GL (Fin 4) F) * ((1 * (pair t h).2) * GeneralLinearGroup.scalar (Fin 4) (b^(1:ℤ)))).val = _
  rw [one_mul,one_mul,zpow_one,entry_scalar,Units.val_mul,entry_scalar,Matrix.mul_smul,
    Units.val_mul,diag_val,diag_val,hu,←Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  simp only [show (pair t h).1.val = A t from rfl,show (pair t h).2.val = B t from rfl]
  rw [show (b^(-2:ℤ)).val = (b:F)⁻¹^2 by rw [_root_.zpow_neg,zpow_ofNat,Units.val_inv_eq_inv_val,inv_pow]; rfl]
  refine ⟨?_,trivial⟩
  apply congrArg (fun M => ((b:F)⁻¹)^2 • M)
  apply congrArg (fun D => D * A t)
  apply congrArg diagonal
  funext i
  by_cases hi : i = 0 <;> simp [hi]

open PfaffianIntegralChart PfaffianIntegralGroup PfaffianWeilOperator in
theorem lift_entries_five (a b : Fˣ) (t : Fin 48 → F) (h : PfaffianIntegralChart.Valid t) :
    let y := PfaffianIntegralGroup.split a * (correct (pair t h) * central b).val
    y.2.val = ((b:F)⁻¹)^2 • (diagonal (fun i => if i.val = 0 then (a:F) * (den t)⁻¹ else 1) * A t) ∧
    y.1.val = (b:F) • B t := by
  let u := (character (pair t h))⁻¹
  have hu : (u:F) = (den t)⁻¹ := by
    rw [Units.val_inv_eq_inv_val]
    rfl
  change (diag a * ((diag u * (pair t h).2) * GeneralLinearGroup.scalar (Fin 5) (b^(-2:ℤ)))).val = _ ∧
    ((1:GL (Fin 5) F) * ((1 * (pair t h).1) * GeneralLinearGroup.scalar (Fin 5) (b^(1:ℤ)))).val = _
  rw [one_mul,one_mul,zpow_one,entry_scalar,Units.val_mul,entry_scalar,Matrix.mul_smul,
    Units.val_mul,diag_val,diag_val,hu,←Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  simp only [show (pair t h).2.val = A t from rfl,show (pair t h).1.val = B t from rfl]
  rw [show (b^(-2:ℤ)).val = (b:F)⁻¹^2 by rw [_root_.zpow_neg,zpow_ofNat,Units.val_inv_eq_inv_val,inv_pow]; rfl]
  refine ⟨?_,trivial⟩
  apply congrArg (fun M => ((b:F)⁻¹)^2 • M)
  apply congrArg (fun D => D * A t)
  apply congrArg diagonal
  funext i
  by_cases hi : i = 0 <;> simp [hi]



theorem center_fiber {T H : Type} [Group T] [Group H] (c : T →* H) (hc : Function.Injective c)
    (x y : H) (a b : T) (he : x * c a = y * c b) :
    ∃ t, t * a = b ∧ ∀ d e, x * c d = y * c e → t * d = e := by
  refine ⟨b*a⁻¹,by simp,fun d e he' => ?_⟩
  have h : a⁻¹*d = b⁻¹*e := by
    apply hc
    rw [map_mul,map_mul,map_inv,map_inv]
    calc
      _ = (x * c a)⁻¹ * (x * c d) := by group
      _ = (y * c b)⁻¹ * (y * c e) := by rw [he,he']
      _ = _ := by group
  rw [mul_assoc,h,mul_inv_cancel_left]

theorem fiber_four (a b a' b' : Fˣ) (g : QuadricWeilGroup.GroupFour F)
    (s t : QuadricWeilGroup.Kernel F) (hs : QuadricWeilGroup.project s = g)
    (he : QuadricWeilGroup.split a * (s * QuadricWeilGroup.central b).val =
      QuadricWeilGroup.split a' * (t * QuadricWeilGroup.central b').val) :
    a = a' ∧ g = QuadricWeilGroup.project t ∧
      ∃ c, c * b = b' ∧ ∀ d e, QuadricWeilGroup.split a * (s * QuadricWeilGroup.central d).val =
        QuadricWeilGroup.split a' * (t * QuadricWeilGroup.central e).val → c*d=e := by
  rw [←QuadricWeilGroup.detEquiv_apply,←QuadricWeilGroup.detEquiv_apply] at he
  have h := (QuadricWeilGroup.detEquiv F).injective he
  obtain ⟨c,hc,hc'⟩ := center_fiber QuadricWeilGroup.central QuadricWeilGroup.central_injective s t b b' (congrArg Prod.snd h)
  refine ⟨congrArg Prod.fst h,?_,c,hc,fun d e hd => ?_⟩
  · have eq := congrArg QuadricWeilGroup.project (congrArg Prod.snd h)
    simpa only [map_mul,QuadricWeilGroup.project_central,hs,mul_one] using eq
  · rw [←QuadricWeilGroup.detEquiv_apply,←QuadricWeilGroup.detEquiv_apply] at hd
    exact hc' d e (congrArg Prod.snd ((QuadricWeilGroup.detEquiv F).injective hd))

theorem fiber_five (a b a' b' : Fˣ) (g : PfaffianWeilGroup.GroupFive F)
    (s t : PfaffianWeilGroup.Kernel F) (hs : PfaffianWeilGroup.project s = g)
    (he : PfaffianWeilGroup.split a * (s * PfaffianWeilGroup.central b).val =
      PfaffianWeilGroup.split a' * (t * PfaffianWeilGroup.central b').val) :
    a = a' ∧ g = PfaffianWeilGroup.project t ∧
      ∃ c, c * b = b' ∧ ∀ d e, PfaffianWeilGroup.split a * (s * PfaffianWeilGroup.central d).val =
        PfaffianWeilGroup.split a' * (t * PfaffianWeilGroup.central e).val → c*d=e := by
  rw [←PfaffianWeilGroup.detEquiv_apply,←PfaffianWeilGroup.detEquiv_apply] at he
  have h := (PfaffianWeilGroup.detEquiv F).injective he
  obtain ⟨c,hc,hc'⟩ := center_fiber PfaffianWeilGroup.central PfaffianWeilGroup.central_injective s t b b' (congrArg Prod.snd h)
  refine ⟨congrArg Prod.fst h,?_,c,hc,fun d e hd => ?_⟩
  · have eq := congrArg PfaffianWeilGroup.project (congrArg Prod.snd h)
    simpa only [map_mul,PfaffianWeilGroup.project_central,hs,mul_one] using eq
  · rw [←PfaffianWeilGroup.detEquiv_apply,←PfaffianWeilGroup.detEquiv_apply] at hd
    exact hc' d e (congrArg Prod.snd ((PfaffianWeilGroup.detEquiv F).injective hd))


end SelmerRank.HigherSiegel
