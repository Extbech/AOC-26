module

import Std

partial def grid_search (grid: Array (List Char)) (top: Nat × Nat × Nat) (count: Int): Int := Id.run do
  if top.2.2 == grid.size - 1 then -- Reached bottom row
    return count
  if top.1 == grid[0]!.length -1 then -- Top search has check all combinations
    return count + grid_search grid (0, grid[0]!.length - 1, top.2.2 + 1) count

  if top.1 == top.2.1 then -- Right pointer reached left pointer
    return count + grid_search grid (top.1 + 1, grid[0]!.length - 1, top.2.2) count

  if grid[top.2.2]![top.1]! == grid[top.2.2]![top.2.1]! ∧ grid[top.2.2]![top.1]! == '#' then
    let Δ := top.2.1 - top.1
    if top.2.2 + Δ < grid.size ∧  grid[top.2.2 + Δ]![top.1]! == grid[top.2.2 + Δ]![top.2.1]! ∧  grid[top.2.2 + Δ]![top.1]! == '#' then
      return grid_search grid (top.1, top.2.1 - 1, top.2.2) count + 1
  return count + grid_search grid (top.1, top.2.1 - 1, top.2.2) count

def count ( grid: Array (List Char) ) : Int :=
  let top: Nat × Nat × Nat := (0, grid[0]!.length - 1, 0)
  grid_search grid top 0

instance : Hashable Float where
  hash x := hash (if x == 0.0 then 0 else x.toBits)

partial def vectorize (grid: Array (Int × Int)) (vectors: Std.HashMap (Float × Float) (List ((Int × Int) × (Int × Int)))) (pos : (Nat × Nat)) : Std.HashMap (Float × Float) (List ((Int × Int) × (Int × Int))) := Id.run do
  if pos.1 == grid.size -1 then
    return vectors
  let u :=  (grid[pos.1]!.1^2 + grid[pos.1]!.2^2).toFloat.sqrt
  let v :=  (grid[pos.2]!.1^2 + grid[pos.2]!.2^2).toFloat.sqrt
  let dot_prod := (grid[pos.1]!.1 * grid[pos.2]!.1 + grid[pos.1]!.2 * grid[pos.2]!.2).toFloat

  let Δ := (((grid[pos.2]!.1 - grid[pos.1]!.1)^2).toFloat + ((grid[pos.2]!.2 - grid[pos.1]!.2)^2).toFloat).sqrt
  let Θ := (dot_prod / (u * v)).acos

  let value := (vectors.getD (Δ, Θ) []).insert (grid[pos.1]!, grid[pos.2]!)
  let updated_vectors := vectors.insert (Δ, Θ) value

  if pos.2 == grid.size - 1 then
    return vectorize grid updated_vectors (pos.1 + 1, pos.1 + 2)
  return vectorize grid updated_vectors (pos.1, pos.2 + 1)

def count2 ( grid: Array (List Char)) : Int := Id.run do
  let mut trees: Array (Int × Int) := #[]
  for (row, y) in grid.zipIdx do
    for (cell, x) in row.zipIdx do
      if cell == '#' then
        trees := trees.push (Int.ofNat x, Int.ofNat y)

  let vectors := vectorize trees {} (0, 1)
  0


public def Day3.sol ( data: Array String ) : Int × Int :=
  (data.map String.toList |> count , 1)


#eval Day3.sol #["#####","#####","#####","#####","#####"]
