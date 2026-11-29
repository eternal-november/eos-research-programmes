import Mathlib
namespace DelayCut
abbrev X := Int × Int × Int
def step (x : X) (a : Int) (lost : Bool) : X :=
  let (p,f,g) := x
  let b : Int := if !lost && a == 1 && p > 0 then 1 else 0
  let c : Int := if !lost && a == -1 && f > 0 then 1 else 0
  (p-b,f-c,g+2*(f-p)+b-c)

def acts (p : List Int) (lost : Nat) : List Int :=
  [p[0]!,p[1]!,p[2]!,p[if lost == 0 then 4 else 3]!,
    p[if lost == 0 then 7 else if lost == 1 then 6 else 5]!]

def trace (p : List Int) (lost : Nat) : List X :=
  (((acts p lost).zipIdx).scanl (fun x (a,t) => step x a (lost == t)) (2,2,0))

def good (p : List Int) (cap : Int) : Bool :=
  (List.range 6).all fun lost =>
    let xs := trace p lost
    let (a,b,_) := xs.getLast!
    a == 0 && b == 0 && xs.all (fun x => decide (|x.2.2| ≤ cap))

def tables : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => [-1,0,1].flatMap fun a => (tables n).map (a :: ·)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem case000 : (tables 5).all (fun p => !good (-1 :: -1 :: -1 :: p) 11) = true := by decide
theorem case001 : (tables 5).all (fun p => !good (-1 :: -1 :: 0 :: p) 11) = true := by decide
theorem case002 : (tables 5).all (fun p => !good (-1 :: -1 :: 1 :: p) 11) = true := by decide
theorem case010 : (tables 5).all (fun p => !good (-1 :: 0 :: -1 :: p) 11) = true := by decide
theorem case011 : (tables 5).all (fun p => !good (-1 :: 0 :: 0 :: p) 11) = true := by decide
theorem case012 : (tables 5).all (fun p => !good (-1 :: 0 :: 1 :: p) 11) = true := by decide
theorem case020 : (tables 5).all (fun p => !good (-1 :: 1 :: -1 :: p) 11) = true := by decide
theorem case021 : (tables 5).all (fun p => !good (-1 :: 1 :: 0 :: p) 11) = true := by decide
theorem case022 : (tables 5).all (fun p => !good (-1 :: 1 :: 1 :: p) 11) = true := by decide
theorem case100 : (tables 5).all (fun p => !good (0 :: -1 :: -1 :: p) 11) = true := by decide
theorem case101 : (tables 5).all (fun p => !good (0 :: -1 :: 0 :: p) 11) = true := by decide
theorem case102 : (tables 5).all (fun p => !good (0 :: -1 :: 1 :: p) 11) = true := by decide
theorem case110 : (tables 5).all (fun p => !good (0 :: 0 :: -1 :: p) 11) = true := by decide
theorem case111 : (tables 5).all (fun p => !good (0 :: 0 :: 0 :: p) 11) = true := by decide
theorem case112 : (tables 5).all (fun p => !good (0 :: 0 :: 1 :: p) 11) = true := by decide
theorem case120 : (tables 5).all (fun p => !good (0 :: 1 :: -1 :: p) 11) = true := by decide
theorem case121 : (tables 5).all (fun p => !good (0 :: 1 :: 0 :: p) 11) = true := by decide
theorem case122 : (tables 5).all (fun p => !good (0 :: 1 :: 1 :: p) 11) = true := by decide
theorem case200 : (tables 5).all (fun p => !good (1 :: -1 :: -1 :: p) 11) = true := by decide
theorem case201 : (tables 5).all (fun p => !good (1 :: -1 :: 0 :: p) 11) = true := by decide
theorem case202 : (tables 5).all (fun p => !good (1 :: -1 :: 1 :: p) 11) = true := by decide
theorem case210 : (tables 5).all (fun p => !good (1 :: 0 :: -1 :: p) 11) = true := by decide
theorem case211 : (tables 5).all (fun p => !good (1 :: 0 :: 0 :: p) 11) = true := by decide
theorem case212 : (tables 5).all (fun p => !good (1 :: 0 :: 1 :: p) 11) = true := by decide
theorem case220 : (tables 5).all (fun p => !good (1 :: 1 :: -1 :: p) 11) = true := by decide
theorem case221 : (tables 5).all (fun p => !good (1 :: 1 :: 0 :: p) 11) = true := by decide
theorem case222 : (tables 5).all (fun p => !good (1 :: 1 :: 1 :: p) 11) = true := by decide
theorem exhibitAtTwelve : good [1,1,-1,-1,-1,-1,1,1] 12 = true := by decide
#print axioms case101
#print axioms case221
#print axioms exhibitAtTwelve
end DelayCut
