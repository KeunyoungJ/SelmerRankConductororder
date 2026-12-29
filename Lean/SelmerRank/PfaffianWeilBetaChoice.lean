import SelmerRank.WeilBetaChoice
import SelmerRank.PfaffianWeilBetaFinite
import SelmerRank.AdelicOrbitDecomposition

/-! Corrected diagonal representatives of the actual level-five adelic
double cosets. They are identically one outside a single finite set of
places. Each class occurs exactly once in the covolume formula. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4800
set_option Elab.async false
noncomputable section
open NumberField MeasureTheory Filter
open scoped Classical NumberField ENNReal

namespace SelmerRank.PfaffianWeilBeta
open PfaffianWeilGroup PfaffianWeilAdeles PfaffianWeilTransport
open HigherWeilClasses WeilBeta
open CubicWeilFinite (canonical canonical_frame)
open QuarticPoint (WeilPGL2Input)
open CubicWeilUnfold (scalar localFactor)

attribute [local instance] QuarticPGLChart.completionNormed QuarticPGLChart.completionSecondCountable
  QuarticPGLChart.completionMeasurable QuarticPGLChart.completionBorel

variable {K : Type} [Field K] [NumberField K]

theorem lift_exists (i : Index K) :
    ∃ x, iN K x = (sT K (pT K (diagonalPair i)))⁻¹ * diagonalPair i := by
  rw [← MonoidHom.mem_range,←exact_det,MonoidHom.mem_ker,map_mul,map_inv,pT_sT,inv_mul_cancel]

def diagonalLift (i : Index K) := (lift_exists i).choose

theorem diagonalLift_val (i : Index K) (v : FinitePrime K) :
    ((diagonalLift i).2 v).val =
      (split (character ((diagonalPair i).2 v)))⁻¹ * (diagonalPair i).2 v :=
  congrArg (fun z : PfaffianWeilAdeles.Pair K => z.2 v) (lift_exists i).choose_spec

theorem diagonalLift_cofinite (i : Index K) :
    ∀ᶠ v in cofinite, (diagonalLift i).2 v = 1 := by
  filter_upwards [(canonical_frame (A i.1)).finite,(canonical_frame (A i.2)).finite] with v hx hy
  have h : (diagonalPair i).2 v = 1 := by
    change ((CubicWeilFinite.diag (canonical (A i.1) v))⁻¹,
      (CubicWeilFinite.diag (canonical (A i.2) v))⁻¹) = 1
    have he (m : ℕ) : CubicWeilFinite.diag (1 : Fin m → (LocalField v)ˣ) = 1 :=
      CubicWeilFinite.diag_one
    simp only [hx,hy,he,inv_one]
    rfl
  apply Subtype.ext
  rw [diagonalLift_val,h,map_one,map_one,inv_one,one_mul]
  rfl

theorem surjective :
    Function.Surjective (fun i : Index K =>
      classOf (δGroup K) (quotientU K) (pG K (diagonalLift i)).2) :=
  corrected_cover (cover_finite K) diagonalLift (fun i => (lift_exists i).choose_spec)

def chosen (q : Class K) : Index K := (surjective q).choose

def beta (q : Class K) : GroupF K := (pG K (diagonalLift (chosen q))).2

theorem beta_spec (q : Class K) : classOf (δGroup K) (quotientU K) (beta q) = q :=
  (surjective q).choose_spec

theorem beta_val (q : Class K) (v : FinitePrime K) :
    beta q v = project ((diagonalLift (chosen q)).2 v) := rfl

theorem beta_cofinite : ∀ᶠ v in cofinite, ∀ q : Class K, beta q v = 1 := by
  apply eventually_all.mpr
  intro q
  filter_upwards [diagonalLift_cofinite (chosen q)] with v hv
  rw [beta_val,hv,map_one]

theorem beta_support (K : Type) [Field K] [NumberField K] :
    ∃ S : Finset (FinitePrime K), ∀ v ∉ S, ∀ q : Class K, beta q v = 1 := by
  have hs := eventually_cofinite.mp (beta_cofinite (K:=K))
  exact ⟨hs.toFinset,fun v hv => not_not.mp (fun h => hv (hs.mem_toFinset.mpr h))⟩

theorem beta_cover (x : GroupF K) :
    ∃ q : Class K, ∃ u : quotientU K, ∃ g : GroupFive K,
      x = (u : GroupF K) * beta q * WeilBeta.finite (δGroup K) g :=
  WeilBeta.representative_cover beta_spec x

theorem beta_unique (q r : Class K)
    (h : ∃ u : quotientU K, ∃ g : GroupFive K,
      beta r = (u : GroupF K) * beta q * WeilBeta.finite (δGroup K) g) : q = r :=
  WeilBeta.representative_unique beta_spec q r h

theorem beta_gamma (q : Class K) :
    gamma (beta q) =
      (betaSubgroup (WeilBeta.finite (δGroup K)) (quotientU K) (beta q)).map
        (WeilBeta.arch (δGroup K)) := rfl

theorem beta_mass (hW : WeilPGL2Input K) [Fintype (Class K)] :
    localFactor K 5 / scalar K ^ 48 *
      (∑ q : Class K, MeasureTheory.covolume (gamma (beta q)) (Arch K) (gauge K)) = 5 :=
  classes_five_finite hW beta_spec

end SelmerRank.PfaffianWeilBeta
