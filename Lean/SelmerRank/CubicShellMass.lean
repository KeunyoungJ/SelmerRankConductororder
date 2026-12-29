import SelmerRank.CubicShellTail
import SelmerRank.CubicArchStabilizerCard

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite NumberField NumberField.InfinitePlace
open MeasureTheory MulAction
open scoped Classical NumberField MatrixGroups ENNReal Pointwise

namespace SelmerRank.CubicPoint
open QuarticPoint CubicArchVolume CubicSiegel
variable {K : Type} [Field K] [NumberField K] {P D : Type}

local instance shellMassNormed (v : InfinitePlace K) : NontriviallyNormedField v.Completion where
  toNormedField := inferInstance
  non_trivial := ⟨2,by rw [quarticArchWindow_norm_two]; norm_num⟩

theorem cubicShellSection_equivalent (v₀ : FinitePrime K) (hInv : FisherCubicDiscriminantInvariant v₀)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (s : ℝ) (hs : 0 < s) :
    ∃ u : CubicArchGroup K, u • cubicShellSection (archPairOf (cubicNormalizedPair f hd)) s = archEmbed f := by
  obtain ⟨u,hu⟩ := cubicArchSection_normalized v₀ hInv f hd
  let c := fun v : InfinitePlace K => quarticArchReal v s
  have hc (v : InfinitePlace K) : c v ≠ 0 := (map_ne_zero _).mpr hs.ne'
  let M := fun v : InfinitePlace K => GeneralLinearGroup.mkOfDetNeZero (scaleMatrix (c v)) (scaleMatrix_det _ (hc v))
  let w : CubicArchGroup K := fun v => op (ProjGenLinGroup.mk (M v))
  refine ⟨u*w⁻¹,?_⟩
  have he : cubicShellSection (archPairOf (cubicNormalizedPair f hd)) s =
      w • (fun v : InfinitePlace K => TernaryCubic.ofCoordinates (cubicWeierstrassCoordinates
        (algebraMap K v.Completion (cubicNormalizedPair f hd).val.1)
        (algebraMap K v.Completion (cubicNormalizedPair f hd).val.2))) := by
    funext v
    let p := archPairOf (cubicNormalizedPair f hd)
    let x := ![archCompletionOfMixed v p.1,archCompletionOfMixed v p.2]
    have e : cubicShellSection p s v = shellRepresentative (c v) x :=
      (shellRepresentative_eq _ (hc v) x).symm
    rw [e,shellRepresentative]
    change (model x).transform (scaleMatrix (c v)) = op (ProjGenLinGroup.mk (M v)) • _
    rw [cubicProjective_smul_mk]
    simp only [model,x,p,archPairOf,archCompletionOfMixed_rational,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rfl
  rw [he,mul_smul,inv_smul_smul,hu]

theorem cubicShellOrbitMass (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (a : IntegralContent K) (ha : contentIdeal (cubicNormalizedPair f hd) = (a.val : NFFractionalIdeal K))
    (hs : ∀ v, (cubicAdelicModel f v).HasPoint)
    (F : ∀ q : CubicAdelicClass K, BetaDomain (cubicAdelicNormalizedBeta q))
    (s d : ℝ) (hs' : 0 < s)
    (hdet : ∀ v : InfinitePlace K, ∀ M : Mat3 v.Completion, cubicWindowBox d M → M.det ≠ 0) :
    (∑' q : CubicAdelicClass K, ∫⁻ g in (F q).F, ∑' x : CubicBetaIntegralPoint q f,
      ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q ⟨x.val,x.property.2⟩)) *
        cubicArchWindowWeight (cubicShellSection (archPairOf (cubicNormalizedPair f hd)) s)
          (archEmbed x.val) g (cubicSmallWindow K d) ∂cubicArchHaarMeasure K) =
      cubicArchHaarMeasure K (cubicSmallWindow K d) /
        (Nat.card (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f):ℝ≥0∞) := by
  obtain ⟨v₀⟩ := finitePrime_nonempty (K:=K)
  obtain ⟨u,hu⟩ := cubicShellSection_equivalent v₀ (hInv v₀) f hd s hs'
  let : Finite (stabilizer (CubicArchGroup K) (cubicShellSection (archPairOf (cubicNormalizedPair f hd)) s)) :=
    ((cubicTail_stabilizer_bound (K:=K) hInv).choose_spec f hd _ u hu).1
  exact cubicActualArchMass hInv f hd a ha hs _ u hu (fun q => (F q).F) _
    (fun q => (F q).domain) (cubicSmallWindow_compact d hdet).measurableSet (cubicSmallWindow_inv d)

theorem cubicShellWindowWeight_indicator (p : ArchPair K) (hp : archRegular p)
    (s : ℝ) (hs : 0 < s) (d : ℝ)
    (hi : Set.InjOn (fun w : CubicArchGroup K => w • cubicShellSection p s) (cubicSmallWindow K d))
    (e : ArchSpace K) (g : CubicArchGroup K) :
    cubicArchWindowWeight (cubicShellSection p s) e g (cubicSmallWindow K d) =
      if ∃ w ∈ cubicSmallWindow K d, e = g • (w • cubicShellSection p s)
      then (3^(Module.finrank ℚ K) : ℝ≥0∞)⁻¹ else 0 := by
  let r := cubicShellSection p s
  let X := {w : CubicArchGroup K // w ∈ cubicSmallWindow K d ∧ e = g • (w • r)}
  have hX : Subsingleton X := ⟨fun x y => Subtype.ext (hi x.property.1 y.property.1
    (MulAction.injective g (x.property.2.symm.trans y.property.2)))⟩
  unfold cubicArchWindowWeight windowMultiplicity
  rw [cubicShellSection_stabilizer_card p hp s hs]
  split
  · rename_i h
    obtain ⟨w,hw,he⟩ := h
    let : Nonempty X := ⟨⟨w,hw,he⟩⟩
    have hcard : Nat.card X = 1 := Nat.card_unique
    rw [hcard,Nat.cast_one,mul_one,Nat.cast_pow,Nat.cast_ofNat]
  · rename_i h
    let : IsEmpty X := ⟨fun x => h ⟨x.val,x.property.1,x.property.2⟩⟩
    simp

end SelmerRank.CubicPoint
