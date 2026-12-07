module

import Std
import AOC26.Day7.LinearSolver
-- also needed at compile time, so that the `#eval` below can run the solver
meta import AOC26.Day7.LinearSolver


inductive Relation
| At : String → (Rat × Rat) → Relation
| Between : String → String → String → Relation
| From : String → String → (Rat × Rat) → Relation
deriving Inhabited

/-- Coordinates are rational: the midpoint of two integer points need not be an integer point (and
in the puzzle input, two of them are not). -/
def Assignment := Std.HashMap String (Rat × Rat)

def Valid (assignment: Assignment) : List Relation → Bool
| [] => True
| (rel :: rels) => match rel with
  | Relation.At id coords => assignment.contains id ∧ assignment.get? id = some coords ∧ Valid assignment rels
  | Relation.Between id id1 id2 =>
      match assignment.get? id, assignment.get? id1, assignment.get? id2 with
      | some (x, y), some (x1, y1), some (x2, y2) =>
          2*x = x1 + x2 ∧ 2*y = y1 + y2 ∧ Valid assignment rels
      | _, _, _ => False
  | Relation.From id id1 (dx, dy) =>
      match assignment.get? id, assignment.get? id1 with
      | some (x, y), some (x1, y1) =>
          x = x1 + dx ∧ y = y1 + dy ∧ Valid assignment rels
      | _, _ => False

def parseCoords (coords: String) : Rat × Rat :=
  let coords := ((coords.split ',').map fun s => (s.dropPrefix "+").toString).toList
  (coords[0]!.toInt!, coords[1]!.toInt!)

/--
## TODO
-/
def parseLine ( line: String ) : Relation := Id.run do
  let lines := ((line.split Char.isWhitespace).map toString).toList
  match lines with
    | id :: "is" :: "at" :: coords :: [] =>
      return Relation.At id (parseCoords coords)
    | id :: "is" :: "between" :: id1 :: "and" :: id2 :: [] => return Relation.Between id id1 id2
    | id :: "is" :: coords :: "from" :: id1 :: [] =>
      return Relation.From id id1 (parseCoords coords)
    | _ => unreachable!

/-! ## Finding a point

Each relation is a linear equation in the unknown coordinates (one system for `x`, one for `y`),
so `findPoint` hands both systems to the verified solver from `AOC26.Day7.LinearSolver`.
-/

section FindPoint
open LinearSolver

attribute [local simp] Rat.add_zero Rat.zero_add

/-- The points a relation mentions. -/
def Relation.names : Relation → List String
  | .At id _ => [id]
  | .Between id id1 id2 => [id, id1, id2]
  | .From id id1 _ => [id, id1]

/-- One coordinate (selected by `proj`) of a relation, as a linear equation `e = 0`. -/
def Relation.toLin (proj : Rat × Rat → Rat) : Relation → Lin
  | .At id c => ⟨[(1, id)], -proj c⟩
  | .Between id id1 id2 => ⟨[(2, id), (-1, id1), (-1, id2)], 0⟩
  | .From id id1 d => ⟨[(1, id), (-1, id1)], -proj d⟩

/-- Solve both coordinate systems, and collect the values of all points mentioned in `rels`. -/
def solveMap (rels : List Relation) : Std.HashMap String (Rat × Rat) :=
  let solX := solve (rels.map (·.toLin Prod.fst))
  let solY := solve (rels.map (·.toLin Prod.snd))
  (rels.flatMap Relation.names).foldl
    (fun m s => m.insert s (canon solX s, canon solY s)) ∅

def findPoint (rels: List Relation) (pt: String): Option (Rat × Rat) :=
  (solveMap rels).get? pt

/-- The relation `r` holds for the assignment `get`. -/
def Holds (get : String → Option (Rat × Rat)) : Relation → Prop
  | .At id c => get id = some c
  | .Between id id1 id2 => ∃ p p1 p2,
      get id = some p ∧ get id1 = some p1 ∧ get id2 = some p2 ∧
      2 * p.1 = p1.1 + p2.1 ∧ 2 * p.2 = p1.2 + p2.2
  | .From id id1 d => ∃ p p1, get id = some p ∧ get id1 = some p1 ∧
      p.1 = p1.1 + d.1 ∧ p.2 = p1.2 + d.2

theorem valid_iff (m : Std.HashMap String (Rat × Rat)) (rels : List Relation) :
    Valid m rels = true ↔ ∀ r ∈ rels, Holds (m.get? ·) r := by
  induction rels with
  | nil => simp [Valid]
  | cons r rels ih =>
    rw [List.forall_mem_cons, ← ih]
    cases r with
    | At id c =>
      simp only [Valid, Holds, decide_eq_true_eq]
      constructor
      · rintro ⟨-, h, hr⟩; exact ⟨h, hr⟩
      · rintro ⟨h, hr⟩
        exact ⟨by simp_all [Std.HashMap.contains_eq_isSome_getElem?], h, hr⟩
    | Between id id1 id2 =>
      simp only [Valid, Holds]
      rcases h : m.get? id with _ | ⟨x, y⟩ <;> rcases h1 : m.get? id1 with _ | ⟨x1, y1⟩ <;>
        rcases h2 : m.get? id2 with _ | ⟨x2, y2⟩ <;> simp [and_assoc]
    | From id id1 d =>
      simp only [Valid, Holds]
      rcases h : m.get? id with _ | ⟨x, y⟩ <;> rcases h1 : m.get? id1 with _ | ⟨x1, y1⟩ <;>
        simp [and_assoc]

/-- One coordinate of an assignment, as an assignment of the solver's unknowns. -/
def coordOf (get : String → Option (Rat × Rat)) (proj : Rat × Rat → Rat) (s : String) : Rat :=
  match get s with
  | some p => proj p
  | none => 0

theorem eval_of_holds {get : String → Option (Rat × Rat)} {r : Relation} (h : Holds get r) :
    (r.toLin Prod.fst).eval (coordOf get Prod.fst) = 0 ∧
      (r.toLin Prod.snd).eval (coordOf get Prod.snd) = 0 := by
  cases r with
  | At id c =>
    simp only [Holds] at h
    simp only [Relation.toLin, Lin.eval, evalTerms, coordOf, h]
    constructor <;> grind
  | Between id id1 id2 =>
    obtain ⟨p, p1, p2, h, h1, h2, hx, hy⟩ := h
    simp only [Relation.toLin, Lin.eval, evalTerms, coordOf, h, h1, h2]
    constructor <;> grind
  | From id id1 d =>
    obtain ⟨p, p1, h, h1, hx, hy⟩ := h
    simp only [Relation.toLin, Lin.eval, evalTerms, coordOf, h, h1]
    constructor <;> grind

theorem holds_of_eval {get : String → Option (Rat × Rat)} {r : Relation}
    {σx σy : String → Rat} (hget : ∀ s ∈ r.names, get s = some (σx s, σy s))
    (hx : (r.toLin Prod.fst).eval σx = 0) (hy : (r.toLin Prod.snd).eval σy = 0) :
    Holds get r := by
  cases r with
  | At id c =>
    simp only [Relation.toLin, Lin.eval, evalTerms] at hx hy
    simp only [Holds, hget id (by simp [Relation.names]), Option.some.injEq]
    refine Prod.ext ?_ ?_ <;> simp <;> grind
  | Between id id1 id2 =>
    simp only [Relation.toLin, Lin.eval, evalTerms] at hx hy
    refine ⟨_, _, _, hget id (by simp [Relation.names]), hget id1 (by simp [Relation.names]),
      hget id2 (by simp [Relation.names]), ?_, ?_⟩ <;> simp <;> grind
  | From id id1 d =>
    simp only [Relation.toLin, Lin.eval, evalTerms] at hx hy
    refine ⟨_, _, hget id (by simp [Relation.names]), hget id1 (by simp [Relation.names]),
      ?_, ?_⟩ <;> simp <;> grind

theorem get?_foldl_insert (l : List String) (f : String → Rat × Rat)
    (m : Std.HashMap String (Rat × Rat)) (s : String) :
    (l.foldl (fun m t => m.insert t (f t)) m).get? s =
      if s ∈ l then some (f s) else m.get? s := by
  induction l generalizing m with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, ih, Std.HashMap.get?_insert]
    by_cases h1 : s ∈ l
    · simp [h1]
    · by_cases h2 : t = s
      · subst h2; simp
      · simp [h1, h2, Ne.symm h2]

/-- If `rels` can be satisfied at all, then `solveMap rels` satisfies it. -/
theorem solveMap_valid {rels : List Relation}
    (h : ∃ (map: Std.HashMap String (Rat × Rat)), Valid map rels) :
    Valid (solveMap rels) rels := by
  obtain ⟨m, hm⟩ := h
  rw [valid_iff] at hm ⊢
  have hs (proj : Rat × Rat → Rat)
      (hproj : ∀ r ∈ rels, (r.toLin proj).eval (coordOf (m.get? ·) proj) = 0) :
      ∃ σ, ∀ e ∈ rels.map (·.toLin proj), e.eval σ = 0 := by
    refine ⟨coordOf (m.get? ·) proj, fun e he => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
    exact hproj r hr
  have hX := solve_spec _ (hs Prod.fst fun r hr => (eval_of_holds (hm r hr)).1)
  have hY := solve_spec _ (hs Prod.snd fun r hr => (eval_of_holds (hm r hr)).2)
  intro r hr
  refine holds_of_eval (fun s hs => ?_) (hX _ (List.mem_map_of_mem hr))
    (hY _ (List.mem_map_of_mem hr))
  have : s ∈ rels.flatMap Relation.names := List.mem_flatMap.2 ⟨r, hr, hs⟩
  simp only [solveMap, get?_foldl_insert, this, ite_true]

theorem findPoint_correct (rels: List Relation) (id: String):
  (∃ (map: Std.HashMap String (Rat × Rat)), Valid map rels) →
  ∃ (map: Std.HashMap String (Rat × Rat)), Valid map rels ∧ findPoint rels id = map.get? id :=
  fun h => ⟨solveMap rels, solveMap_valid h, rfl⟩

end FindPoint

/--
## TODO
- A is +40,-30 from B --> B is -40,+30 from A
- A is between B and C --> A = (B+C) / 2 --> 2A = B+C --> B = 2A-C

### Realization
This approach does not work. There are no direct connections from any starting point to X.
-/
def findAndFlipInstruction (map: Std.HashMap String (String × String)) (id :String) : String × String :=
  let v := (map.filter fun _ v => (v.2.split ',').toList.contains id).toList[0]!
  if v.2.1 == "between" then
    let other_id := (((v.2.2.split ',').map toString).filter fun (x) => x ≠ id).toList[0]!
    ("between_flipped", v.1 ++ "," ++ other_id)
  else
    let coords := ((v.2.1.split ',').map fun (x) => ((x.toString).dropPrefix "+").toInt! * -1).toList
    ((toString coords[0]! ++ "," ++ toString coords[1]!), v.1)


/--
## GOATED
-/
partial def recurseInstructions ( map: Std.HashMap String (String × String)) (id: String) : Int × Int := Id.run do
  let (operation, value) := map[id]!
  match operation with
    | "=" => return (((value.split ',').toList[0]!.toString).toInt!, ((value.split ',').toList[1]!.toString).toInt!)
    | "between" => (
      let coord1 := recurseInstructions map (value.split ',').toList[0]!.toString
      let coord2 := recurseInstructions map (value.split ',').toList[1]!.toString
      return ((coord1.1 + coord2.1) / 2, (coord1.2 + coord2.2) / 2)
    )
    | _ => (
      let coords := recurseInstructions map value
      let (Δx, Δy) := ((((operation.split ',').toList[0]!.toString).dropPrefix "+").toInt!, (((operation.split ',').toList[1]!.toString).dropPrefix "+").toInt!)
      return (coords.1 + Δx, coords.2 + Δy)
    )


/--
From the puzzle description:
```
As he hands you the document from the inside of his hat, the Elf warns you to be careful;
there are a lot of extra unrelated instructions in there for non-shovel things.
What are the coordinates of the SHOVEL?
```

Proabably hints at not parsing the entire thing, so parse as you go starting from instruction:
`SHOVEL is ...`
-/
def findCords (data : Array String) (id: String) : String :=
  match findPoint (data.toList.map parseLine) id with
  | some p => toString p
  | none => s!"{id} not found"

public def Day7.sol ( data : Array String) : String × String :=
  (findCords data "SHOVEL", findCords data "X")


#eval findCords #[
  "A is at 10606,13707",
  "B is +17,-161 from A",
  "C is -91,+60 from D",
  "E is at 10379,13888",
  "G is +0,-0 from H",
  "SHOVEL is between F and C",
  "F is at 9960,13817",
  "D is between E and B"
] "SHOVEL"
