import SelmerRank.HigherKramerRootScale

/-! Permute the three rational roots to place the close pair last
and rescale the isolated one by the common distance. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)
local notation "F" => LocalField v
local notation "w" => localValuation v
local instance kramerRationalPairChar (v : FinitePrime K) : CharZero (LocalField v) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

theorem kramer_rational_pair (hv : (6:𝓞 K) ∉ v.asIdeal)
    (d : Kˣ) (he : ordPrime K v d = 1)
    (p : LocalIntegers v × LocalIntegers v) (hp : localPrimitive v p)
    (hd : w (localEquation v p).Δ < 1)
    (hg : ¬ (p.1 ∈ localResidueIdeal v 2 ∧ p.2 ∈ localResidueIdeal v 3 ∧
      w (localEquation v p).Δ = residueThreshold 6))
    (r s t : F) (hr : shortRhs (localEquation v p) r = 0)
    (hs : shortRhs (localEquation v p) s = 0) (ht : shortRhs (localEquation v p) t = 0)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    ∃ x y z b : F, shortRhs (localEquation v p) x = 0 ∧ shortRhs (localEquation v p) y = 0 ∧
      shortRhs (localEquation v p) z = 0 ∧ y ≠ z ∧ w (x-y) = w b ∧ w (x-z) = w b ∧
      w (y-z) < w b ∧ (b = 1 ∨ b = (finiteUnitsMap v d).val) := by
  let W := localEquation v p
  let a := finiteUnitsMap v d
  have hu : w a.val = WithZero.exp (-1) := by
    change w (algebraMap K F d.val) = _
    rw [localValuation_algebraMap_exp v d.ne_zero,coeffOrder_unit,he]
  have hv' (x y : F) : w (x-y) = w (y-x) := by rw [show x-y = -(y-x) by ring,(w).map_neg]
  have ha (x y z : F) (hx : shortRhs W x = 0) (hy : shortRhs W y = 0)
      (hz : shortRhs W z = 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (h₁ : w (x-z) ≤ w (x-y)) (h₂ : w (y-z) ≤ w (x-y)) :
      ∃ x y z b : F, shortRhs W x = 0 ∧ shortRhs W y = 0 ∧ shortRhs W z = 0 ∧
        y ≠ z ∧ w (x-y) = w b ∧ w (x-z) = w b ∧ w (y-z) < w b ∧ (b = 1 ∨ b = a.val) := by
    obtain ⟨hb,hh⟩ := kramer_triple_scale v hv p hp hd hg x y z hx hy hz hxy hxz hyz h₁ h₂
    obtain ⟨b,hb',hb⟩ : ∃ b : F, w (x-y) = w b ∧ (b = 1 ∨ b = a.val) := by
      rcases hb with hb|hb
      · exact ⟨1,by rw [hb,map_one],Or.inl rfl⟩
      · exact ⟨a.val,hb.trans hu.symm,Or.inr rfl⟩
    have hm : w (x-y) ≤ max (w (x-z)) (w (y-z)) := by
      rw [show x-y = x-z-(y-z) by ring]
      exact (w).map_sub _ _
    rcases hh with hh|hh
    · exact ⟨y,x,z,b,hy,hx,hz,hxz,(hv' _ _).trans hb',
        (le_antisymm h₂ ((le_max_iff.mp hm).resolve_left hh.not_ge)).trans hb',hh.trans_eq hb',hb⟩
    · exact ⟨x,y,z,b,hx,hy,hz,hyz,hb',
        (le_antisymm h₁ ((le_max_iff.mp hm).resolve_right hh.not_ge)).trans hb',hh.trans_eq hb',hb⟩
  by_cases h₁ : w (r-t) ≤ w (r-s)
  · by_cases h₂ : w (s-t) ≤ w (r-s)
    · exact ha r s t hr hs ht hrs hrt hst h₁ h₂
    · exact ha s t r hs ht hr hst hrs.symm hrt.symm
        (by rw [hv' s r]; exact (not_le.mp h₂).le)
        (by rw [hv' t r]; exact h₁.trans (not_le.mp h₂).le)
  · by_cases h₂ : w (s-t) ≤ w (r-t)
    · exact ha r t s hr ht hs hrt hrs hst.symm (not_le.mp h₁).le (by rw [hv' t s]; exact h₂)
    · exact ha s t r hs ht hr hst hrs.symm hrt.symm
        (by rw [hv' s r]; exact (not_le.mp h₁).le.trans (not_le.mp h₂).le)
        (by rw [hv' t r]; exact (not_le.mp h₂).le)

end SelmerRank.HigherRecord

