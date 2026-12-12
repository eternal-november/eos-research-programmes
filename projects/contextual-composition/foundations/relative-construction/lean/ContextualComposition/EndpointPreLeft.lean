module
public import ContextualComposition.OneSidedCommaRecovery

@[expose] public section
namespace ContextualComposition.OneSidedCommaRecovery
open CategoryTheory
universe u v w z k t m
variable {K K' : Type v} [Category.{w} K] [Category.{w} K']
variable {H H' : Type t} [Category.{m} H] [Category.{m} H']
variable {L L' : Type z} [Category.{k} L] [Category.{k} L']

private theorem square_ext {e : K ⥤ Type u} {d : L ⥤ Type u} {e' : K' ⥤ Type u} {d' : L' ⥤ Type u}
    {pull : K' ⥤ K} {push : L ⥤ L'} {x : Comma e d} {y : Comma e' d'}
    {uExt : e.obj (pull.obj y.left) ⟶ e'.obj y.left} {vExt : d.obj x.right ⟶ d'.obj (push.obj x.right)}
    {s t : EndpointSquare e d e' d' pull push x y uExt vExt}
    (hl : s.left = t.left) (hr : s.right = t.right) : s = t := by
  cases s
  cases t
  cases hl
  cases hr
  rfl

variable (J : K ⥤ H) (J' : K' ⥤ H') (ff : J.FullyFaithful)
variable (E : H ⥤ Type u) (d : L ⥤ Type u) (E' : H' ⥤ Type u) (d' : L' ⥤ Type u)
variable (pull : K' ⥤ K) (pull' : H' ⥤ H) (push : L ⥤ L')
variable (x : Comma (J ⋙ E) d) (y : Comma (J' ⋙ E') d')
variable (β : J.obj (pull.obj y.left) ≅ pull'.obj (J'.obj y.left))
variable (uExt : (J ⋙ E).obj (pull.obj y.left) ⟶ (J' ⋙ E').obj y.left)
variable (vExt : d.obj x.right ⟶ d'.obj (push.obj x.right))
variable (uExt' : E.obj (pull'.obj (J'.obj y.left)) ⟶ E'.obj (J'.obj y.left))
variable (h : E.map β.hom ≫ uExt' = uExt)

include h in
/-- The comparison square for the extension alone preserves the left side of the body equation. -/
theorem endpointPreLeft_leftBody (a : x.left ⟶ pull.obj y.left) :
    E.map (J.map a ≫ β.hom) ≫ uExt' ≫ y.hom = (J ⋙ E).map a ≫ uExt ≫ y.hom := by
  rw [E.map_comp, Category.assoc, ← Category.assoc (E.map β.hom), h]
  rfl

/-- A compatible leg at this endpoint suffices. In the strict case use the identity comparison and the original leg. -/
def endpointPreLeftOfLeg :
    EndpointSquare (J ⋙ E) d (J' ⋙ E') d' pull push x y uExt vExt ≃
      EndpointSquare E d E' d' pull' push ((Comma.preLeft J E d).obj x)
        ((Comma.preLeft J' E' d').obj y) uExt' vExt where
  toFun s := ⟨J.map s.left ≫ β.hom, s.right,
    (endpointPreLeft_leftBody J J' E d E' d' pull pull' x y β uExt uExt' h s.left).trans s.comm⟩
  invFun t := ⟨ff.preimage (t.left ≫ β.inv), t.right, by
    have k := endpointPreLeft_leftBody J J' E d E' d' pull pull' x y β uExt uExt' h
      (ff.preimage (t.left ≫ β.inv))
    erw [ff.map_preimage, Category.assoc t.left, β.inv_hom_id, Category.comp_id] at k
    exact k.symm.trans t.comm⟩
  left_inv s := by
    apply square_ext
    case hr => rfl
    change ff.preimage ((J.map s.left ≫ β.hom) ≫ β.inv) = s.left
    rw [Category.assoc, β.hom_inv_id, Category.comp_id, ff.preimage_map]
  right_inv t := by
    apply square_ext
    case hr => rfl
    change J.map (ff.preimage (t.left ≫ β.inv)) ≫ β.hom = t.left
    erw [ff.map_preimage, Category.assoc, β.inv_hom_id, Category.comp_id]

/-- Transport the contravariant extension through the inverse comparison. The content leg and both bodies are unchanged. -/
def endpointPreLeft :
    EndpointSquare (J ⋙ E) d (J' ⋙ E') d' pull push x y uExt vExt ≃
      EndpointSquare E d E' d' pull' push ((Comma.preLeft J E d).obj x)
        ((Comma.preLeft J' E' d').obj y) (E.map β.inv ≫ uExt) vExt :=
  endpointPreLeftOfLeg J J' ff E d E' d' pull pull' push x y β uExt vExt _ (by
    rw [← Category.assoc, ← E.map_comp, β.hom_inv_id, E.map_id, Category.id_comp])

variable (s : EndpointSquare (J ⋙ E) d (J' ⋙ E') d' pull push x y uExt vExt)
variable (t' : EndpointSquare E d E' d' pull' push ((Comma.preLeft J E d).obj x)
    ((Comma.preLeft J' E' d').obj y) (E.map β.inv ≫ uExt) vExt)

theorem endpointPreLeft_left :
    (endpointPreLeft J J' ff E d E' d' pull pull' push x y β uExt vExt s).left =
      J.map s.left ≫ β.hom := rfl

theorem endpointPreLeft_right :
    (endpointPreLeft J J' ff E d E' d' pull pull' push x y β uExt vExt s).right = s.right := rfl

theorem endpointPreLeft_symm_left :
    ((endpointPreLeft J J' ff E d E' d' pull pull' push x y β uExt vExt).symm t').left =
      ff.preimage (t'.left ≫ β.inv) := rfl

theorem endpointPreLeft_symm_right :
    ((endpointPreLeft J J' ff E d E' d' pull pull' push x y β uExt vExt).symm t').right = t'.right := rfl

/-- Preservation and reflection of the actual body equation for arbitrary candidate grades. -/
theorem endpointPreLeft_body_iff (a : x.left ⟶ pull.obj y.left) (b : push.obj x.right ⟶ y.right) :
    E.map (J.map a ≫ β.hom) ≫ (E.map β.inv ≫ uExt) ≫ y.hom = x.hom ≫ vExt ≫ d'.map b ↔
    (J ⋙ E).map a ≫ uExt ≫ y.hom = x.hom ≫ vExt ≫ d'.map b := by
  rw [endpointPreLeft_leftBody J J' E d E' d' pull pull' x y β uExt (E.map β.inv ≫ uExt) (by
    rw [← Category.assoc, ← E.map_comp, β.hom_inv_id, E.map_id, Category.id_comp])]

end ContextualComposition.OneSidedCommaRecovery
