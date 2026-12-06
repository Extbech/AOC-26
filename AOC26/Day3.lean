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


def count2 ( grid: Array (List Char)) : Int := Id.run do
  let mut trees: Array (Int × Int) := {}
  let mut count := 0
  for (row, y) in grid.zipIdx do
    for (cell, x) in row.zipIdx do
      if cell == '#' then
        trees := trees.push (Int.ofNat x, Int.ofNat y)
  for i in [0:trees.size] do
    for j in [0:trees.size] do
      if i == j then
        continue
      let v := (trees[i]!.1 - trees[j]!.1, trees[i]!.2 - trees[j]!.2)
      let v_r := (-v.2, v.1)
      let (q, p) := ((trees[i]!.1 + v_r.1, trees[i]!.2 + v_r.2), (trees[j]!.1 + v_r.1, trees[j]!.2 + v_r.2))
      if trees.contains q ∧ trees.contains p then
        count := count + 1

  Int.ofNat count / 4


public def Day3.sol ( data: Array String ) : String × String :=
  (toString (data.map String.toList |> count) , toString (data.map String.toList |> count2))


-- #eval Day3.sol #["#####","#####","#####","#####","#####"]
-- #eval Day3.sol #["#######","#######","#######","#######","#######","#######","#######"]
