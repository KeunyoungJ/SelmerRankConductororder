import SelmerRank.HigherHilbertLocalPair

/-! A finite set of good places detects the squareclasses with even
valuations outside it. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField Classical nonZeroDivisors
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K] (good : FinitePrime K → Prop)

def squareSelmerRep (S : Finset (FinitePrime K)) (a : SquareSelmer S) : Kˣ :=
  Quotient.out a.val

theorem square_selmer_rep (S : Finset (FinitePrime K)) (a : SquareSelmer S) :
    squareClass (squareSelmerRep S a) = a.val := Quotient.out_eq a.val

theorem square_selmer_even (S : Finset (FinitePrime K)) (a : SquareSelmer S)
    (v : FinitePrime K) (hv : v ∉ S) : (2:ℤ) ∣ ordPrime K v (squareSelmerRep S a) := by
  apply (valuation_mod_eq_one_iff 2 v _).mp
  rw [show powerClass 2 (squareSelmerRep S a) = a.val from square_selmer_rep S a]
  exact a.property v hv

theorem square_selmer_member (S : Finset (FinitePrime K)) (x : Kˣ)
    (h : ∀ v, v ∉ S → (2:ℤ) ∣ ordPrime K v x) : squareClass x ∈ SquareSelmer S :=
  fun v hv => (valuation_mod_eq_one_iff 2 v x).mpr (h v hv)

theorem local_square_congr (v : FinitePrime K) (x y : Kˣ) (h : squareClass x = squareClass y) :
    squareClass (finiteUnitsMap v x) = squareClass (finiteUnitsMap v y) := by
  rw [←div_eq_one,←map_div (squareClass (K:=K)),square_class_one] at h
  obtain ⟨z,hz⟩ := h
  rw [←div_eq_one,←map_div (squareClass (K:=LocalField v)),←map_div,←hz,map_pow,square_class_one]
  exact ⟨_,rfl⟩

def DetectsSquares (S : Finset (FinitePrime K)) : Prop :=
  ∀ x : Kˣ, squareClass x ∈ SquareSelmer S →
    (∀ v ∈ S, good v → squareClass (finiteUnitsMap v x) = 1) → squareClass x = 1

theorem square_witness_set (T : Finset (FinitePrime K))
    (hex : ∀ d : Kˣ, squareClass d ≠ 1 → ∀ S : Finset (FinitePrime K),
      ∃ v ∉ S, good v ∧ squareClass (finiteUnitsMap v d) ≠ 1) :
    ∃ S : Finset (FinitePrime K), T ⊆ S ∧ DetectsSquares good S := by
  let : Finite (SquareSelmer T) :=
    powerSelmerFiniteness_proved (K:=K) T 2 T.finite_toSet (by decide)
  let : Fintype (SquareSelmer T) := Fintype.ofFinite _
  let D := {a : SquareSelmer T // a.val ≠ 1}
  have h (a : D) : ∃ v : FinitePrime K, good v ∧ squareClass (finiteUnitsMap v (squareSelmerRep T a.val)) ≠ 1 := by
    obtain ⟨v,_,hg,hv⟩ := hex (squareSelmerRep T a.val) (by rw [square_selmer_rep]; exact a.property) T
    exact ⟨v,hg,hv⟩
  choose p hp using h
  let S := T ∪ Finset.univ.image p
  refine ⟨S,Finset.subset_union_left,fun x hx he => ?_⟩
  have hx' : squareClass x ∈ SquareSelmer T := by
    apply square_selmer_member
    intro v hv
    by_cases hv' : v ∈ S
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hv').resolve_left hv)
      exact local_square_even _ _ (he _ hv' (hp a).1)
    exact (valuation_mod_eq_one_iff 2 _ _).mp (hx v hv')
  by_contra hn
  let a : D := ⟨⟨squareClass x,hx'⟩,hn⟩
  obtain ⟨hg,hv⟩ := hp a
  apply hv
  rw [←local_square_congr _ x (squareSelmerRep T a.val) (square_selmer_rep T a.val).symm]
  exact he _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))) hg


theorem square_detection (S : Finset (FinitePrime K)) (h : DetectsSquares good S)
    (a b : SquareSelmer S)
    (he : ∀ v ∈ S, good v → squareClass (finiteUnitsMap v (squareSelmerRep S a)) =
      squareClass (finiteUnitsMap v (squareSelmerRep S b))) : a = b := by
  have hx : squareClass (squareSelmerRep S a / squareSelmerRep S b) ∈ SquareSelmer S := by
    rw [map_div,square_selmer_rep,square_selmer_rep]
    exact (SquareSelmer S).div_mem a.property b.property
  have ht := h _ hx (fun v hv hg => by rw [map_div,map_div,he v hv hg,div_self'])
  rw [map_div,square_selmer_rep,square_selmer_rep] at ht
  exact Subtype.ext (div_eq_one.mp ht)

end SelmerRank.HigherRecord
