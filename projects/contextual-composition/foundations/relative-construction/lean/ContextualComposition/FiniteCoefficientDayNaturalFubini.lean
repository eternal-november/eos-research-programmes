module
public import ContextualComposition.FiniteCoefficientDayOccurrence

@[expose] public section
noncomputable section
namespace ContextualComposition.FiniteCoefficientFamilies.Expansion
open CategoryTheory MonoidalCategory Opposite NativeFinitePush NativeFinitePush.DependentFibre
open NativeFinitePush.DependentFibre.RigGridNativeAdapter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [SmallCategory C]
variable {T : MonoidalCategory C} (tSymm : @SymmetricCategory C _ T) {S : MonoidalCategory C} [sSymm : @SymmetricCategory C _ S]
attribute [local instance] SmallDay.binary SmallDay.nullary SmallDay.rightPreserves SmallDay.tensorData SmallDay.monoidal SmallDay.braided SmallDay.symmetric symmetricOpposite
variable (δ : Distributor S T) (r : RightZero S T) (l : LeftZero S T)
variable (h : AccumulationLaws tSymm δ r l) (a : AssociatorLaws δ r l)
local notation "R" => dayGather δ l
local notation "L" => dayLeftGather δ r
local notation "U" => op (zeroDay T)
local notation "J" => dayUnitCompat δ l (AccumulationLaws.multiplyZero h) (AccumulationLaws.multiplySum h)
local notation "N" => dayGridBinary (@SymmetricCategory.toBraidedCategory C _ T tSymm) δ r l (AccumulationLaws.exchange h) (AccumulationLaws.binaryZero h) (AccumulationLaws.zeroBinary h) (AccumulationLaws.zeroOverlap h)


section Transport
variable {E D : Type*} [Category* E] [Category* D]
/-- Transfer the functor laws to given maps using their squares against a family of isomorphisms. -/
def functorOfSquare (P : E ⥤ D) (Q : E → D)
    (q : ∀ {X Y : E}, (X ⟶ Y) → (Q X ⟶ Q Y)) (e : ∀ X, P.obj X ≅ Q X)
    (w : ∀ {X Y : E} (f : X ⟶ Y), P.map f ≫ (e Y).hom = (e X).hom ≫ q f) : E ⥤ D where
  obj := Q
  map := q
  map_id X := by
    apply (cancel_epi (e X).hom).mp
    rw [← w, P.map_id, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f g := by
    apply (cancel_epi (e X).hom).mp
    rw [← w, P.map_comp, Category.assoc, w g, ← Category.assoc, w f, Category.assoc]
end Transport

variable (n : ℕ)

/-- Fold the parents and children jointly, then apply the original native accumulation. -/
def jointObject (D : Fin n → NativeDependentPair U) :=
  (dependentInputFold R L J n (fun i => (D i).ordered)).accumulate R L J

def jointMap {D E : Fin n → NativeDependentPair U} (p : D ⟶ E) :
    jointObject tSymm δ r l h n D ⟶ jointObject tSymm δ r l h n E := by
  letI := leftFactorBraided δ r h.leftUnit h.rightUnit h.reassociation h.braid
  letI := rightFactorBraided tSymm δ r h.leftUnit h.rightUnit h.reassociation h.braid
  let hl := leftGather_agrees δ r h.leftUnit h.rightUnit h.reassociation h.braid
  let hr := rightGather_agrees tSymm δ r l h.leftUnit h.rightUnit h.reassociation h.braid h.zeroSwap
  exact (dependentInputFoldMap R L N (dayOuterNat δ l) (dayLeftNat δ r) hl hr J n
    (fun i => (p i).ordered)).accumulate R L J N (dayLeftNat δ r) hl

def fubiniComponent (D : Fin n → NativeDependentPair U) :
    (separateAccumulations tSymm δ r l h n).obj D ≅ jointObject tSymm δ r l h n D :=
  let e := dayOrderedFubini tSymm δ r l h a n (fun i => (D i).ordered)
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

theorem fubiniSquare {D E : Fin n → NativeDependentPair U} (p : D ⟶ E) :
    (separateAccumulations tSymm δ r l h n).map p ≫ (fubiniComponent tSymm δ r l h a n E).hom =
      (fubiniComponent tSymm δ r l h a n D).hom ≫ jointMap tSymm δ r l h n p :=
  dayOrderedFubini_natural tSymm δ r l h a n (D:=fun i => (D i).ordered) (E:=fun i => (E i).ordered)
    (fun i => (p i).ordered)

def jointAccumulation : (Fin n → NativeDependentPair U) ⥤ Aug (standardPush (C:=(C ⥤ Type u)ᵒᵖ)) U :=
  functorOfSquare (separateAccumulations tSymm δ r l h n) (jointObject tSymm δ r l h n)
    (jointMap tSymm δ r l h n) (fubiniComponent tSymm δ r l h a n) (fubiniSquare tSymm δ r l h a n)

/-- The component and its inverse are both augmented maps, natural for all native parent and child arrows. -/
def dayFubini : separateAccumulations tSymm δ r l h n ≅ jointAccumulation tSymm δ r l h a n :=
  NatIso.ofComponents (fubiniComponent tSymm δ r l h a n) (fubiniSquare tSymm δ r l h a n)

end ContextualComposition.FiniteCoefficientFamilies.Expansion
