import SelmerRank.WeilBetaFinite
import SelmerRank.PfaffianWeilBeta
import SelmerRank.HigherWeilDomain

/-! Finiteness of the level-five double coset set, by lifting to the
determinant kernel and correcting the split determinant at a fixed
pair of diagonal ideal representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4900
set_option Elab.async false
noncomputable section
open Matrix NumberField MeasureTheory
open scoped Classical MatrixGroups NumberField ENNReal

namespace SelmerRank.PfaffianWeilBeta
open PfaffianWeilGroup PfaffianWeilLocal PfaffianWeilAdeles PfaffianWeilTransport
open HigherWeilClasses HigherWeilOrdinary WeilBeta
open QuarticPoint (WeilPGL2Input)
open CubicWeilUnfold (scalar localFactor)

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]
abbrev Index (K : Type) [Field K] [NumberField K] := Q 5 K × Q 5 K

def integralPair (K : Type) [Field K] [NumberField K] : Subgroup (PfaffianWeilAdeles.Pair K) :=
  (pairU K).comap (MonoidHom.snd _ _)

def diagonalPair (q : Index K) : PfaffianWeilAdeles.Pair K :=
  (asPair K).symm ((1,base (A q.1)),(1,base (A q.2)))

theorem diagonal_commute {F : Type} [Field F] (d : Fin 5 → Fˣ) (t : Fˣ) :
    Commute ((CubicWeilFinite.diag d)⁻¹) (PfaffianWeilGroup.diag t) := by
  apply Commute.inv_left
  change CubicWeilFinite.diag d * PfaffianWeilGroup.diag t = _
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,CubicWeilFinite.diag_val,PfaffianWeilGroup.diag_val,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

theorem diagonal_split (q : Index K) (t : Kˣ) :
    Commute (diagonalPair q) (δPair K (split t)) := by
  apply Prod.ext
  · change 1 * (δPair K (split t)).1 = (δPair K (split t)).1 * 1
    rw [one_mul,mul_one]
  · apply RestrictedProduct.ext
    intro v
    let f := algebraMap K (LocalField v)
    change (diagonalPair q).2 v * matrixPairMap 5 5 f (split t) =
      matrixPairMap 5 5 f (split t) * (diagonalPair q).2 v
    let x := CubicWeilFinite.canonical (A q.1) v
    let y := CubicWeilFinite.canonical (A q.2) v
    let z := Units.map f.toMonoidHom t
    have hb : (diagonalPair q).2 v =
        ((CubicWeilFinite.diag x)⁻¹,(CubicWeilFinite.diag y)⁻¹) := rfl
    rw [split_map,hb]
    apply Prod.ext
    · exact (Commute.one_right ((CubicWeilFinite.diag x)⁻¹)).eq
    · exact (diagonal_commute y z).eq

theorem ambient_cover (x : PfaffianWeilAdeles.Pair K) :
    ∃ q : Index K, ∃ a : PairGL K, x * δPair K a * (diagonalPair q)⁻¹ ∈ integralPair K := by
  obtain ⟨q,a,ha⟩ := representative_cover (asPair K x).1.2
  obtain ⟨r,d,hd⟩ := representative_cover (asPair K x).2.2
  exact ⟨(q,r),(a,d),fun v => ⟨ha v,hd v⟩⟩

theorem cover_finite (K : Type) [Field K] [NumberField K] :
    FiniteCover (iN K) (pG K) (δGroup K) (quotientU K) (δPair K) character split
      ((sT K).comp (pT K)) (integralPair K) diagonalPair where
  onto := pG_surjective K
  integral x h v := ⟨x.2 v,h v,rfl⟩
  kills x := by
    have hx : pT K (iN K x) = 1 := by
      rw [← MonoidHom.mem_ker,exact_det]
      exact ⟨x,rfl⟩
    rw [MonoidHom.comp_apply,hx,map_one]
  preserves _ h v := split_integral v (character_integral v (h v))
  split := character_split
  natural a := by
    rw [MonoidHom.comp_apply,δ_character]
    apply Prod.ext
    · exact funext fun v => (split_map (algebraMap K v.Completion) (character a)).symm
    · exact RestrictedProduct.ext _ _ fun v =>
        (split_map (algebraMap K (LocalField v)) (character a)).symm
  lift a ha := ⟨δKer K ⟨a,ha⟩,project ⟨a,ha⟩,(δ_incl K ⟨a,ha⟩).symm,δ_project K _⟩
  commutes := diagonal_split
  covers x := ambient_cover (iN K x)

theorem class_embedding : Nonempty (Class K ↪ Index K) :=
  WeilBeta.class_embedding (cover_finite K)

instance finiteClass : Finite (Class K) := WeilBeta.class_finite (cover_finite K)

theorem class_card : Nat.card (Class K) ≤ Nat.card (Q 5 K) * Nat.card (Q 5 K) := by
  obtain ⟨e⟩ := class_embedding (K:=K)
  rw [←Nat.card_prod]
  exact Nat.card_le_card_of_injective e e.injective

theorem classes_five_finite (hW : WeilPGL2Input K) [Fintype (Class K)] {β : Class K → GroupF K}
    (hβ : ∀ q, classOf (δGroup K) (quotientU K) (β q) = q) :
    localFactor K 5 / scalar K ^ 48 *
      (∑ q, MeasureTheory.covolume (gamma (β q)) (Arch K) (gauge K)) = 5 := by
  simpa only [tsum_fintype] using classes_five hW hβ

end SelmerRank.PfaffianWeilBeta
