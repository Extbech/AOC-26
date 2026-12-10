module

import Std

open Classical


def findSheltersPure (grid : Array (Array Char)) : Array (Nat × Nat) :=
    (grid.zipIdx.map fun (row, y) => row.zipIdx.filterMap fun (el, x) => (
        if el == 'S' then
            some (x, y)
        else
            none
    )).flatten

def robotDistances (grid : Array (Array Char)) : Std.HashMap (Nat × Nat) Nat := Id.run do
    let mut queue : Array (Nat × Nat) := #[]
    let mut distances : Std.HashMap (Nat × Nat) Nat := {}
    for (row, y) in grid.zipIdx do
        for (cell, x) in row.zipIdx do
            if cell == '@' then
                let position := (x, y)
                queue := queue.push position
                distances := distances.insert position 0
    let mut head := 0
    while head < queue.size do
        let (x, y) := queue[head]!
        let distance := distances[(x, y)]!
        head := head + 1
        let neighbors := #[(x + 1, y), (x, y + 1), (x - 1, y), (x, y - 1)]
        for position@(nx, ny) in neighbors do
            if ny < grid.size && nx < grid[ny]!.size &&
                grid[ny]![nx]! != '#' && (distances[position]?).isNone then
                distances := distances.insert position (distance + 1)
                queue := queue.push position
    return distances

def minimizeMoves (grid : Array (Array Char)) : Int :=
    let distances := robotDistances grid
    Int.ofNat ((findSheltersPure grid).map (distances.getD · 0)).sum

def splitGrids (data : Array String) : Array (Array String) := Id.run do
    let mut grids := #[]
    let mut current := #[]
    for line in data do
        if line.isEmpty then
            if !current.isEmpty then
                grids := grids.push current
                current := #[]
        else
            current := current.push line
    if !current.isEmpty then
        grids := grids.push current
    return grids

public def Day10.sol (data : Array String) : (String × String) :=
    let totals := (splitGrids data).map fun rows =>
        minimizeMoves (rows.map fun line => line.toSlice.chars.toArray)
    (toString totals.prod, "")



/-!
# Theorem maxing
-/
def SquaredDistance (p q: Nat × Nat) : Nat :=
    ((p.1 - q.1:Int)^2 + (p.2 - q.2:Int)^2).toNat


/--
For all points in Path: Pᵢ = Pᵢ - Pᵢ₋₁ = 1
-/
def Path := {P : (Array (Nat × Nat)) // P.size > 0 ∧ ∀ i, i > 0 ∧ i < P.size -> SquaredDistance P[i]! P[i - 1]! == 1 }


/--
A valid path start at A shelter and has last position on a robot in the grid.
And only traverse through valid squares (no obstacles.)
-/
def ValidPath (grid : Array (Array Char)) (path : Path) : Prop := ∀ (i : Nat), i < path.1.size ->
    let p := path.1[i]!
    let p_start := path.1[0]!
    let p_end := path.1[path.1.size - 1]!
    #[p, p_start, p_end].all (fun (p_all) =>
        p_all.2 < grid.size ∧ grid[p_all.2]!.size > p_all.1) ∧
    grid[p.2]![p.1]! != '#' ∧ grid[p_start.2]![p_start.1]! == 'S' ∧ grid[p_end.2]![p_end.1]! == '@'


def ShortesPath (grid : Array (Array Char)) (path : Path) : Prop := ∀ (other_p : Path), ValidPath grid other_p ->
    if ValidPath grid path then
        path.1.size ≤  other_p.1.size
    else
        False

def sumPaths (paths: Array Path) : Nat :=
    (paths.map fun (x) => x.1.size - 1).sum

theorem minimizeMovesSpec ( grid : Array (Array Char) ) :
    ∀ paths: Array Path, (paths.map fun(x) => x.1[0]!) = findSheltersPure grid ∧
    (∀ path ∈ paths, ValidPath grid path ∧ ShortesPath grid path) ->
    sumPaths paths = minimizeMoves grid
 :=
    sorry
