import SelmerRank.CubicAdelicModels

set_option autoImplicit false
noncomputable section
open Matrix Matrix.ProjGenLinGroup MulOpposite Filter
open scoped Classical MatrixGroups NumberField BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

abbrev CubicAdelicAdmissible (f : TernaryCubic K) :=
  AdmissibleCoset (cubicAdelicU (K := K)) f cubicAdelicModel cubicAdelicIntegral

/-- Here the exceptional set in the restricted product can contain every
discriminant prime. The sharper order-one bound is needed only in the sieve. -/
theorem cubicAdelicAdmissible_card (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (harrival : ∀ v : FinitePrime K, ∃ g : LocalCubicPGL v, (g • cubicAdelicModel f v).IsLocalIntegral v) :
    Finite (CubicAdelicAdmissible f) ∧ Nonempty (CubicAdelicAdmissible f) ∧
      Nat.card (CubicAdelicAdmissible f) =
        ∏ᶠ v : FinitePrime K, Nat.card (LocalCubicAdmissible v (cubicAdelicModel f v)) := by
  let P := fun (v : FinitePrime K) (g : TernaryCubic (LocalField v)) => g.IsLocalIntegral v
  have hΔ (v : FinitePrime K) : (cubicAdelicModel f v).discriminant v ≠ 0 := by
    rw [cubicAdelicModel_disc]
    exact (map_ne_zero _).mpr hd
  have hfin (v : FinitePrime K) : Finite (LocalCubicAdmissible v (cubicAdelicModel f v)) := by
    obtain ⟨g,hg⟩ := harrival v
    exact localCubicAdmissible_finite_of_arrival v (hInv v) (cubicAdelicModel f v) (hΔ v) g hg
  let s := {v : FinitePrime K | ¬ ∃ hf : (cubicAdelicModel f v).IsLocalIntegral v,
    localNatOrder v (ternaryCubicDiscriminant ((cubicAdelicModel f v).localIntegralCoeffs v hf)) = 0}
  have hs : s.Finite := eventually_cofinite.mp (cubicAdelicModel_eventually_good f hd)
  let S := hs.toFinset
  have hg : ∀ v ∉ S, P v (cubicAdelicModel f v) ∧
      Nat.card (LocalProductAdmissible localCubicU (cubicAdelicModel f) P v) = 1 := by
    intro v hv
    have h := (Set.Finite.mem_toFinset hs).not.mp hv
    have hgood : ∃ hf : (cubicAdelicModel f v).IsLocalIntegral v,
      localNatOrder v (ternaryCubicDiscriminant ((cubicAdelicModel f v).localIntegralCoeffs v hf)) = 0 :=
      not_not.mp h
    obtain ⟨hf,hν⟩ := hgood
    refine ⟨hf,?_⟩
    change Nat.card (LocalCubicAdmissible v (cubicAdelicModel f v)) = 1
    rw [localCubicAdmissible_card]
    exact admissibleCubicCosets_good_card v (hInv v) _ hf (hΔ v) hν
  obtain ⟨hF,hcard⟩ := restrictedProductAdmissible_card localCubicU (cubicAdelicModel f) P S hg hfin
  let e := restrictedProductAdmissibleEquiv localCubicU (cubicAdelicModel f) P S hg
  have hex (v : S) : Nonempty (LocalProductAdmissible localCubicU (cubicAdelicModel f) P v.val) := by
    obtain ⟨g,ha⟩ := harrival v.val
    exact ⟨admissibleCosetMk (localCubicU v.val) (cubicAdelicModel f v.val) id (P v.val) g ha⟩
  exact ⟨hF,⟨e.symm (fun v => Classical.choice (hex v))⟩,hcard⟩

theorem cubicAdelicAdmissible_card_of_soluble (hInv : ∀ v : FinitePrime K, FisherCubicDiscriminantInvariant v)
    (f : TernaryCubic K) (hd : ternaryCubicDiscriminant f.coordinates ≠ 0)
    (hs : ∀ v : FinitePrime K, (cubicAdelicModel f v).HasPoint)
    (hp : ∀ v : FinitePrime K, ∃ A B : LocalIntegers v,
      4*(A : LocalField v)^3+27*(B : LocalField v)^2 ≠ 0 ∧
      ternaryCubicExplicitInvariantPair.evalA (cubicAdelicModel f v).coordinates = 6^4*(A : LocalField v) ∧
      ternaryCubicExplicitInvariantPair.evalB (cubicAdelicModel f v).coordinates = 6^6*(B : LocalField v)) :
    Finite (CubicAdelicAdmissible f) ∧ Nonempty (CubicAdelicAdmissible f) ∧
      Nat.card (CubicAdelicAdmissible f) =
        ∏ᶠ v : FinitePrime K, Nat.card (admissibleCubicCosets v (cubicAdelicModel f v)) := by
  have ha (v : FinitePrime K) : ∃ g : LocalCubicPGL v, (g • cubicAdelicModel f v).IsLocalIntegral v := by
    obtain ⟨A,B,hD,hA,hB⟩ := hp v
    obtain ⟨_,g,hg,hgi,_⟩ := TernaryCubic.admissibleCosets_nonempty v (hInv v) _ (hs v) A B hD hA hB
    exact ⟨op (ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero g hg)),by
      rw [cubicProjective_smul_mk]
      exact hgi⟩
  simpa only [localCubicAdmissible_card] using cubicAdelicAdmissible_card hInv f hd ha

end SelmerRank
