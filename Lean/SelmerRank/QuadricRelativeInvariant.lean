import SelmerRank.QuadricDiscriminantCoordinates

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
open scoped Classical

namespace SelmerRank
variable {F : Type} [Field F] [CharZero F]

theorem quadricPairTransform_relative_resolvent (Q P : Matrix (Fin 4) (Fin 4) F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) (hg : g.det≠0) :
    quadricResolventQuartic (quadricPairTransform Q P g h).1 (quadricPairTransform Q P g h).2 =
      ((quadricResolventQuartic Q P).transform g.transpose).scaleCoeffs ((g.det*h.det)^2) := by
  apply BinaryQuartic.eq_of_eval_eq
  intro x y
  rw [quadricResolventQuartic_eval,quadricPairTransform,quadricResolvent_congruence,
    quadricResolvent_linearCombination,BinaryQuartic.scaleCoeffs_eval,BinaryQuartic.transform_eval,
    quadricResolventQuartic_eval,Matrix.det_transpose]
  field_simp
  simp only [Matrix.transpose_apply]
  ring_nf

theorem quadricPairTransform_relative_discriminant (Q P : Matrix (Fin 4) (Fin 4) F)
    (g : Matrix (Fin 2) (Fin 2) F) (h : Matrix (Fin 4) (Fin 4) F) (hg : g.det≠0) :
    (quadricResolventQuartic (quadricPairTransform Q P g h).1 (quadricPairTransform Q P g h).2).discInvariant =
      (g.det*h.det)^12*(quadricResolventQuartic Q P).discInvariant := by
  rw [quadricPairTransform_relative_resolvent Q P g h hg,BinaryQuartic.discInvariant,BinaryQuartic.discInvariant,
    quartic_I_scale,quartic_J_scale,BinaryQuartic.transform_I _ _ (by simpa using hg),
    BinaryQuartic.transform_J _ _ (by simpa using hg)]
  ring

end SelmerRank
