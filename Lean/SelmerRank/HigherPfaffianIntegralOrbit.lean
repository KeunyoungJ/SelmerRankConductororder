import SelmerRank.HigherPfaffianCartanValue
import SelmerRank.HigherPfaffianTraceProjection
import SelmerRank.MatrixSpanCentralAction

/-! Integral transport for unit discriminant models and the short-section orbit over an algebraically closed field. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

variable (O : ValuationSubring F)
local notation "ι" => algebraMap O F

theorem trace_cartan_scaled (g : M) (U V : Matrix N N O) (p : N → Fˣ)
    (hg : g = U.map ι * diagonal (fun i => (p i).val) * V.map ι)
    (t : Fˣ) (ht : ∀ i, traceVal O (p i * t) = 0) :
    ∃ G : Matrix N N O, G.map ι = t.val • g := by
  choose u hu using fun i => trace_val_lift O _ (ht i)
  refine ⟨U * diagonal (fun i => (u i).val) * V, ?_⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero ι),hg,← Matrix.smul_mul,
    ← Matrix.mul_smul, ← diagonal_smul]
  congr 2
  apply congrArg diagonal
  funext i
  exact (hu i).trans (mul_comm _ _)

theorem trace_cartan_det (U V : Matrix N N O) (hU : IsUnit U.det) (hV : IsUnit V.det)
    (p : N → Fˣ) :
    O.valuation (U.map ι * diagonal (fun i => (p i).val) * V.map ι).det =
      O.valuation (∏ i,p i).val := by
  rw [det_mul,det_mul,det_diagonal,map_mul,map_mul]
  have hprod : (∏ i,p i).val = ∏ i,(p i).val := map_prod (Units.coeHom F) p Finset.univ
  rw [hprod]
  have h (W : Matrix N N O) (hW : IsUnit W.det) : O.valuation (W.map ι).det = 1 := by
    change O.valuation ((ι).mapMatrix W).det = 1
    rw [← (ι).map_det]
    exact (O.valuation_eq_one_iff _).mp hW
  rw [h _ hU,h _ hV,one_mul,mul_one]

variable [CharZero F]

theorem trace_cartan_action (x y : Fin 50 → O) (U R V W : Matrix N N O)
    (hV : IsUnit V.det) (hW : IsUnit W.det) (p q : N → Fˣ)
    (he : pfaffianVectorTransform (ι ∘ x)
      (U.map ι * diagonal (fun i => (p i).val) * V.map ι)
      (R.map ι * diagonal (fun i => (q i).val) * W.map ι) = ι ∘ y) :
    pfaffianVectorTransform (ι ∘ (pfaffianActionMatrix U R *ᵥ x))
      (diagonal fun i => (p i).val) (diagonal fun i => (q i).val) =
        ι ∘ (pfaffianActionMatrix V⁻¹ W⁻¹ *ᵥ y) := by
  have ha (A B : Matrix N N O) (z : Fin 50 → O) :
      ι ∘ (pfaffianActionMatrix A B *ᵥ z) =
        pfaffianVectorTransform (ι ∘ z) (A.map ι) (B.map ι) :=
    (pfaffianActionVector_map ι A B z).trans (pfaffianActionMatrix_field _ _ _)
  have hb (A : Matrix N N O) (hA : IsUnit A.det) : A.map ι * A⁻¹.map ι = 1 := by
    rw [← Matrix.map_mul, mul_nonsing_inv A hA, Matrix.map_one _ (map_zero ι) (map_one ι)]
  rw [ha,ha,← he,pfaffianVectorTransform_mul,pfaffianVectorTransform_mul,
    mul_assoc _ (V.map ι),mul_assoc _ (W.map ι),hb V hV,hb W hW,mul_one,mul_one]


theorem trace_integral_transporter (x y : Fin 50 → O)
    (hx : IsUnit (pfaffianDiscriminant x)) (g h : M) (hd : g.det * h.det^2 = 1)
    (he : pfaffianVectorTransform (ι ∘ x) g h = ι ∘ y) :
    ∃ G H : Matrix N N O, G.det * H.det^2 = 1 ∧ pfaffianActionMatrix G H *ᵥ x = y := by
  have hd' := mul_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  obtain ⟨U,V,hU,hV,p,hg⟩ := valuation_cartan_units O g hd'.1
  obtain ⟨R,W,hR,hW,q,hh⟩ := valuation_cartan_units O h (fun hz => hd'.2 (by rw [hz,zero_pow (by decide)]))
  have hp : O.valuation ((∏ i,p i).val * (∏ i,q i).val ^ 2) = 1 := by
    have hv := congrArg O.valuation hd
    rw [hg,hh,map_mul,map_pow, trace_cartan_det O U V hU hV,
      trace_cartan_det O R W hR hW,map_one] at hv
    rw [map_mul,map_pow,hv]
  have hx' : IsUnit (pfaffianDiscriminant (pfaffianActionMatrix U R *ᵥ x)) := by
    rw [pfaffianActionMatrix_charZero_relative pfaffian_relative _ _ _ hU.ne_zero hR.ne_zero]
    exact ((hU.mul (hR.pow _)).pow _).mul hx
  obtain ⟨hp',hq'⟩ := trace_val_diagonal O _ _ hx' p q hp
    (trace_cartan_action O _ _ U R V W hV hW p q (by rw [← hg,← hh]; exact he))
  obtain ⟨G,hG⟩ := trace_cartan_scaled O g U V p hg _ hp'
  obtain ⟨H,hH⟩ := trace_cartan_scaled O h R W q hh _ hq'
  have hι : Function.Injective ι := fun _ _ => Subtype.ext
  refine ⟨G,H,hι ?_, ?_⟩
  · rw [map_mul,map_pow,(ι).map_det,(ι).map_det,map_one]
    change (G.map ι).det * (H.map ι).det ^ 2 = 1
    rw [hG,hH,det_smul,det_smul,Fintype.card_fin,show (q 0 ^ 2).val = (q 0).val ^ 2 from rfl,Units.val_inv_eq_inv_val]
    calc
      _ = ((q 0).val ^ 2) ^ 5 * ((q 0).val⁻¹ ^ 5) ^ 2 * (g.det * h.det ^ 2) := by ring
      _ = 1 := by rw [hd,mul_one]; field_simp
  · funext i
    apply hι
    have hey := pfaffianActionVector_map ι G H x
    rw [pfaffianActionMatrix_field,hG,hH,show (q 0 ^ 2).val = (q 0).val ^ 2 from rfl,Units.val_inv_eq_inv_val,
      ← inv_inv (q 0).val,inv_inv ((q 0).val⁻¹)] at hey
    rw [pfaffianVectorTransform_central _ _ _ _ (inv_ne_zero (q 0).ne_zero)] at hey
    exact congrFun (hey.trans he) i


theorem trace_proper_orbit [IsAlgClosed F] (x : Fin 50 → F)
    (hx : pfaffianDiscriminant x ≠ 0) :
    ∃ (a b : F) (g h : M), g.det*h.det^2 = 1 ∧
      pfaffianVectorTransform x g h = SectionKernel.pfaffianSection a b := by
  obtain ⟨A,j,hj,hd,a,b,g,h,hχ,he⟩ := trace_specialization_model x hx
  have hy : pfaffianVectorTransform (algebraMap A _ ∘ (j ∘ MvPolynomial.X)) g h =
      algebraMap A _ ∘ SectionKernel.pfaffianSection a b :=
    he.trans (pfaffianSection_map (algebraMap A _) a b).symm
  obtain ⟨G,H,hG,hH⟩ := trace_integral_transporter A _ _ hd g h hχ hy
  obtain ⟨c,d,u,v,hc,hv⟩ := trace_specialize_orbit x j hj G H a b hG hH
  exact ⟨c,d,u,v,hc,(pfaffianActionMatrix_field x u v).symm.trans hv⟩

theorem bhargava_ho_pfaffian_orbit_direct : BhargavaHoPfaffianOrbit := by
  intro F _ _ _ x hx
  obtain ⟨a,b,g,h,hd,he⟩ := trace_proper_orbit x hx
  exact ⟨a,b,g,h,hd.trans_ne one_ne_zero,he⟩

end SelmerRank.HigherRecord
