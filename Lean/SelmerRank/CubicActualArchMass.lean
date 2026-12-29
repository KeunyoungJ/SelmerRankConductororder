import SelmerRank.CubicArchStabilizer
import SelmerRank.CubicBodyWeight

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]
open MulAction CubicSiegel MeasureTheory
open scoped ENNReal Pointwise

variable (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (a : IntegralContent K) (ha : contentIdeal (cubicNormalizedPair f hd) = (a.val : NFFractionalIdeal K))
    (hs : ∀ v, (cubicAdelicModel f v).HasPoint)

include hInv hd ha hs in
theorem cubicBetaIntegralPoint_weight (q : CubicAdelicClass K) (x : CubicBetaIntegralPoint q f) :
    cubicFullVectorWeight a (cubicBodyVector q ⟨x.val,x.property.2⟩) = cubicAdelicLocalWeight f := by
  let y : CubicBodyPoint q := ⟨x.val,x.property.2⟩
  obtain ⟨g,hg⟩ := x.property.1
  change g • f = x.val at hg
  have hmodel : cubicAdelicNormalizedBeta q • cubicAdelicModel x.val =
      (cubicAdelicNormalizedBeta q * cubicAdelicDiagonal g) • cubicAdelicModel f := by
    rw [←hg,cubicAdelicModel_smul,mul_smul]
  unfold cubicFullVectorWeight cubicAdelicLocalWeight
  apply finprod_congr
  intro v
  let l := (cubicAdelicNormalizedBeta q * cubicAdelicDiagonal g) v
  have he : cubicLocalVectorModel v (cubicBodyVector q y v) = l • cubicAdelicModel f v :=
    (cubicBodyVector_model q y v).trans (congrFun hmodel v)
  obtain ⟨G,hG⟩ := ProjGenLinGroup.mk_surjective l.unop
  have hG' : op (ProjGenLinGroup.mk G) = l := unop_injective hG
  have hn : ternaryCubicDeltaStarData.eval (cubicBodyVector q y v) ≠ 0 := by
    intro hz
    rw [ternaryCubicDeltaStar_eval] at hz
    have h := (mul_eq_zero.mp hz).resolve_left (by
      intro h
      have h' := congrArg (LocalIntegers v).subtype h
      rw [map_zero,map_neg,map_ofNat] at h'
      let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
      norm_num at h')
    let hf := cubicLocalVectorModel_integral v (cubicBodyVector q y v)
    have h' := (cubicLocalVectorModel v (cubicBodyVector q y v)).localIntegralDiscriminant_map v hf
    rw [cubicLocalVectorModel_integralCoeffs v _ hf,h,ZeroMemClass.coe_zero,he,
      cubicProjective_discriminant v (hInv v),cubicAdelicModel_disc] at h'
    exact (map_ne_zero _).mpr hd h'.symm
  have hc : cubicVectorContent v a (cubicBodyVector q y v) := by
    let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K (LocalField v)).injective
    have h := ternaryCubicTransform_invariants v (hInv v) (cubicAdelicModel f v) _ G.det_ne_zero
    rw [cubicAdelicModel,TernaryCubic.coordinates_ofCoordinates,
      ←ternaryCubicExplicitInvariantPair.evalA_map,←ternaryCubicExplicitInvariantPair.evalB_map] at h
    apply (cubicVectorContent_iff v a _ (cubicNormalizedPair f hd) ?_ ?_).mpr
    · rw [←contentIdeal_count,ha]
      rfl
    · rw [he,←hG',cubicProjective_smul_mk,cubicAdelicModel,h.1]
      simp [cubicNormalizedPair,map_ofNat]
      field_simp
    · rw [he,←hG',cubicProjective_smul_mk,cubicAdelicModel,h.2]
      simp [cubicNormalizedPair,map_ofNat]
      field_simp
  have hp : (cubicLocalVectorModel v (cubicBodyVector q y v)).HasPoint := by
    rw [he,←hG',cubicProjective_smul_mk]
    exact (TernaryCubic.hasPoint_transform_iff _ _ G.det_ne_zero).mpr (hs v)
  change cubicVectorPlaceWeight v a (cubicBodyVector q y v) = _
  rw [cubicVectorPlaceWeight,ite_eq_left ⟨hn,hc,hp⟩,he,←localCubicAdmissible_card]
  congr 2
  exact Nat.card_congr (AdmissibleCoset.translateEquiv (localCubicU v) l
    (cubicAdelicModel f v) (fun h => h.IsLocalIntegral v))

include hInv hd in
theorem cubicNormalizedOrbitMass_ennreal
    (harrival : ∀ v, ∃ g : LocalCubicPGL v, (g • cubicAdelicModel f v).IsLocalIntegral v)
    [Finite (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f)] :
    ENNReal.ofReal (cubicNormalizedOrbitMass f) =
      ENNReal.ofReal (cubicAdelicLocalWeight f) *
        ∑' o : CubicNormalizedIntegralOrbits f,
          (Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta o.1)) o.2.out.val):ℝ≥0∞)⁻¹ := by
  let : Finite (CubicNormalizedIntegralOrbits f) := (cubicNormalizedOrbitMass_eq hInv f hd harrival).1
  let : Fintype (CubicNormalizedIntegralOrbits f) := Fintype.ofFinite _
  have hl : 0 ≤ cubicAdelicLocalWeight f := finprod_nonneg (fun _ => by positivity)
  rw [cubicNormalizedOrbitMass,ENNReal.ofReal_mul hl,finsum_eq_sum_of_fintype,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  let T := stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta o.1)) o.2.out.val
  let G := (PGL(Fin 3,K))ᵐᵒᵖ
  let S := stabilizer G o.2.out.val
  let : Finite S := Finite.of_equiv _ (stabilizerEquivStabilizerOfOrbitRel
    (show orbitRel G (TernaryCubic K) o.2.out.val f from o.2.out.property.1)).symm.toEquiv
  let : Finite T := Finite.of_injective (fun t : T => (⟨t.val.val,t.property⟩ : S))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun s : S => s.val) h)))
  have hpos : 0 < (Nat.card T:ℝ) := by exact_mod_cast Nat.card_pos (α:=T)
  change ENNReal.ofReal (1/(Nat.card T:ℝ)) = (Nat.card T:ℝ≥0∞)⁻¹
  rw [ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div]


include hInv hd ha hs in
theorem cubicIntegralArrival (v : FinitePrime K) :
    ∃ g : LocalCubicPGL v, (g • cubicAdelicModel f v).IsLocalIntegral v := by
  let p := cubicNormalizedPair f hd
  have hp : 0 ≤ contentOrder v p := by
    rw [←contentIdeal_count,ha]
    exact contentAt_nonneg a v
  obtain ⟨hA,hB⟩ := nonnegative_content_orders p v hp
  let φ := algebraMap K (LocalField v)
  let A : LocalIntegers v := ⟨φ p.val.1,localValuation_algebraMap_le_one v _ hA⟩
  let B : LocalIntegers v := ⟨φ p.val.2,localValuation_algebraMap_le_one v _ hB⟩
  have hD : 4*(A : LocalField v)^3 + 27*(B : LocalField v)^2 ≠ 0 := by
    have h : 4*p.val.1^3 + 27*p.val.2^2 ≠ 0 := p.property
    simpa only [A,B,map_add,map_mul,map_pow,map_ofNat] using (map_ne_zero φ).mpr h
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap φ.injective
  obtain ⟨_,g,hg,hgi,_⟩ := TernaryCubic.admissibleCosets_nonempty v (hInv v) _ (hs v) A B hD
    (by
      rw [cubicAdelicModel,TernaryCubic.coordinates_ofCoordinates,←ternaryCubicExplicitInvariantPair.evalA_map]
      simp [A,p,φ,cubicNormalizedPair,map_ofNat]
      field_simp)
    (by
      rw [cubicAdelicModel,TernaryCubic.coordinates_ofCoordinates,←ternaryCubicExplicitInvariantPair.evalB_map]
      simp [B,p,φ,cubicNormalizedPair,map_ofNat]
      field_simp)
  exact ⟨op (ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero g hg)),by
    rw [cubicProjective_smul_mk]
    exact hgi⟩

include hInv hd ha hs in
theorem cubicActualArchMass
    (r : ArchSpace K) [Finite (stabilizer (CubicArchGroup K) r)]
    (u : CubicArchGroup K) (hu : u • r = archEmbed f)
    (F : CubicAdelicClass K → Set (CubicArchGroup K)) (W : Set (CubicArchGroup K))
    (hF : ∀ q, IsFundamentalDomain (cubicBetaArchGroup (cubicAdelicNormalizedBeta q))
      (F q) (cubicArchHaarMeasure K))
    (hW : MeasurableSet W) (hw : W⁻¹ = W) :
    (∑' q : CubicAdelicClass K, ∫⁻ g in F q, ∑' x : CubicBetaIntegralPoint q f,
      ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q ⟨x.val,x.property.2⟩)) *
        cubicArchWindowWeight r (archEmbed x.val) g W ∂cubicArchHaarMeasure K) =
      cubicArchHaarMeasure K W / (Nat.card (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f):ℝ≥0∞) := by
  let : Finite (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f) := cubicRationalStabilizer_finite f r u hu
  have harrival := cubicIntegralArrival hInv f hd a ha hs
  let α := ENNReal.ofReal (cubicAdelicLocalWeight f)
  have hterm (q : CubicAdelicClass K) :
      (∫⁻ g in F q, ∑' x : CubicBetaIntegralPoint q f,
        ENNReal.ofReal (cubicFullVectorWeight a (cubicBodyVector q ⟨x.val,x.property.2⟩)) *
          cubicArchWindowWeight r (archEmbed x.val) g W ∂cubicArchHaarMeasure K) =
      α * (cubicArchHaarMeasure K W * ∑' o : CubicBetaIntegralOrbit q f,
        (Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val):ℝ≥0∞)⁻¹) := by
    simp_rw [cubicBetaIntegralPoint_weight hInv f hd a ha hs,ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [cubicBetaLatticeUnfolding q f r u hu (F q) W (hF q) hW hw]
  calc
    _ = ∑' q : CubicAdelicClass K, α * (cubicArchHaarMeasure K W * ∑' o : CubicBetaIntegralOrbit q f,
        (Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val):ℝ≥0∞)⁻¹) :=
          tsum_congr hterm
    _ = cubicArchHaarMeasure K W * (α * ∑' o : CubicNormalizedIntegralOrbits f,
        (Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta o.1)) o.2.out.val):ℝ≥0∞)⁻¹) := by
      rw [ENNReal.tsum_mul_left]
      simp_rw [ENNReal.tsum_mul_left]
      rw [←ENNReal.tsum_sigma (fun q : CubicAdelicClass K => fun o : CubicBetaIntegralOrbit q f =>
        (Nat.card (stabilizer (cubicBetaGroup (cubicAdelicNormalizedBeta q)) o.out.val):ℝ≥0∞)⁻¹)]
      ac_rfl
    _ = cubicArchHaarMeasure K W * ENNReal.ofReal (cubicNormalizedOrbitMass f) := by
      rw [cubicNormalizedOrbitMass_ennreal hInv f hd harrival]
    _ = _ := by
      rw [(cubicNormalizedOrbitMass_eq hInv f hd harrival).2]
      have hpos : 0 < (Nat.card (stabilizer (PGL(Fin 3,K))ᵐᵒᵖ f):ℝ) := by exact_mod_cast Nat.card_pos
      rw [ENNReal.ofReal_div_of_pos hpos,ENNReal.ofReal_one,ENNReal.ofReal_natCast,one_div,div_eq_mul_inv]

end SelmerRank
