import SelmerRank.HigherSwanEquivariant
import SelmerRank.HigherSwanPolynomials
import SelmerRank.HigherSwanApproximation
import SelmerRank.HigherInertiaFixed

/-! Geometric auxiliary torsion points on nearby curves, including the
identity, are matched by a Galois-equivariant bijection. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Filter NumberField WeierstrassCurve
open scoped Classical NumberField Topology
namespace SelmerRank.HigherRecord
attribute [local instance] inertiaNormedField inertiaNormedAlgebra inertiaUltra
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "E" => AlgebraicClosure F
local notation "p" => auxiliaryPrime v
variable (W V : WeierstrassCurve (LocalField v))

def localPointChart (P : GeometricPoints W) : E × E × E :=
  match P with
  | .zero => (0,0,0)
  | .some x y _ => (1,x,y)

theorem local_point_chart_injective : Function.Injective (localPointChart v W) := by
  rintro (_|⟨x,y,h⟩) (_|⟨u,z,h'⟩) he
  · rfl
  · exact (zero_ne_one (congrArg Prod.fst he)).elim
  · exact (one_ne_zero (congrArg Prod.fst he)).elim
  · exact Affine.Point.some.injEq .. |>.mpr (Prod.mk.inj (congrArg Prod.snd he))

theorem local_point_chart_dist (σ : GaloisAut F) (P : GeometricPoints W) (Q : GeometricPoints V) :
    dist (localPointChart v W (galoisPointMap W σ P))
      (localPointChart v V (galoisPointMap V σ Q)) = dist (localPointChart v W P) (localPointChart v V Q) := by
  have hd (x y : E) : dist (σ x) (σ y) = dist x y := by
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact (spectralNorm_eq_of_equiv σ _).symm
  have h₀ (x : E) : dist 0 (σ x) = dist 0 x := by simpa using hd 0 x
  have h₁ (x : E) : dist (σ x) 0 = dist x 0 := by simpa using hd x 0
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y _ =>
      change dist (0,0,0) (1,σ x,σ y) = dist (0,0,0) (1,x,y)
      rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,h₀,h₀]
  | some x y _ =>
    cases Q with
    | zero =>
      change dist (1,σ x,σ y) (0,0,0) = dist (1,x,y) (0,0,0)
      rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,h₁,h₁]
    | some u z _ =>
      change dist (1,σ x,σ y) (1,σ u,σ z) = dist (1,x,y) (1,u,z)
      rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,hd,hd]

theorem local_torsion_near [W.IsShortNF] (hW : W.Δ ≠ 0)
    (r : ℝ) (hr : 0 < r) (P : localGeometricTorsion v W) :
    ∀ᶠ a in 𝓝 ((W⁄E).a₄,(W⁄E).a₆), ∀ V : WeierstrassCurve F, V.IsShortNF →
      V.Δ ≠ 0 → ((V⁄E).a₄,(V⁄E).a₆) = a →
      ∃ Q : localGeometricTorsion v V, dist (localPointChart v W P.val) (localPointChart v V Q.val) < r := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hW)
  let : (W⁄E).IsShortNF := by
    constructor <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map]
  let : (W⁄E).IsElliptic := by change (W.map (algebraMap F E)).IsElliptic; infer_instance
  rcases P with ⟨P,hP⟩
  cases P with
  | zero =>
    exact Eventually.of_forall fun a V _ _ _ => ⟨⟨0,by simp⟩,by simpa [localPointChart] using hr⟩
  | some x y h =>
    have hx := (short_torsion_x_iff p (auxiliary_prime_cases v) (W⁄E) x y h).mpr hP
    have hy := shortPoint_equation (W⁄E) x y h
    filter_upwards [short_torsion_xy_near p _ x y hx hy r hr] with a ha
    intro V hV hn he
    let := hV
    let : V.IsElliptic := V.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hn)
    let : (V⁄E).IsShortNF := by
      constructor <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map]
    let : (V⁄E).IsElliptic := by change (V.map (algebraMap F E)).IsElliptic; infer_instance
    subst a
    obtain ⟨u,z,hu,hz,hd,hd'⟩ := ha
    have hc : (V⁄E).toAffine.Nonsingular u z := by
      apply Affine.equation_iff_nonsingular.mp
      rw [Affine.equation_iff]
      simpa [(V⁄E).a₁_of_isShortNF,(V⁄E).a₂_of_isShortNF,(V⁄E).a₃_of_isShortNF] using hz
    refine ⟨⟨.some u z hc,(short_torsion_x_iff p (auxiliary_prime_cases v) (V⁄E) u z hc).mp hu⟩,?_⟩
    change dist (1,x,y) (1,u,z) < r
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_self,dist_eq_norm,dist_eq_norm]
    exact ⟨hr,hd,hd'⟩

theorem local_torsion_nhds [W.IsShortNF] (hW : W.Δ ≠ 0) :
    ∀ᶠ a in 𝓝 ((W⁄E).a₄,(W⁄E).a₆), ∀ V : WeierstrassCurve F, V.IsShortNF →
      V.Δ ≠ 0 → ((V⁄E).a₄,(V⁄E).a₆) = a → LocalTorsionMatch v W V := by
  let : Finite (localGeometricTorsion v W) := Nat.finite_of_card_ne_zero
    ((local_torsion_card v W hW).trans_ne (pow_ne_zero _ (auxiliaryPrime_spec v).1.ne_zero))
  let f := fun P : localGeometricTorsion v W => localPointChart v W P.val
  obtain ⟨r,hr,hsep⟩ := finite_separation f ((local_point_chart_injective v W).comp Subtype.val_injective)
  have h := Filter.eventually_all.mpr (local_torsion_near v W hW r hr)
  filter_upwards [h] with a ha
  intro V hV hn he
  let : Finite (localGeometricTorsion v V) := Nat.finite_of_card_ne_zero
    ((local_torsion_card v V hn).trans_ne (pow_ne_zero _ (auxiliaryPrime_spec v).1.ne_zero))
  apply local_torsion_match v W V
  exact finite_equivariant_approx f (fun P : localGeometricTorsion v V => localPointChart v V P.val)
    (localGeometricAction v W) (localGeometricAction v V)
    (fun σ P Q => local_point_chart_dist v W V σ P.val Q.val)
    ((local_torsion_card v W hW).trans (local_torsion_card v V hn).symm)
    r hsep (fun P => ha P V hV hn he)

end SelmerRank.HigherRecord

