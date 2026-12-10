module


def findShelters (grid : Array (Array Char)) : Array (Nat × Nat) := Id.run do
    let mut m := #[]
    for y in [0:grid.size] do
        for x in [0:grid[y]!.size] do
            if grid[y]![x]! == 'S' then
                m <- m.push (y, x)
    return m

/--
## Brute force with BFS

1. Find shelters positions --> `[S₁ S₂, S₃, Sₙ...]`
2. Loop through each shelter
3. Run a BFS on shelter to find the closest robot and use that as its path.
4. Update grid to make the path used an obstacle.
6. If shelter can not reach a robot go back to previous one and change which robot it picked and try again.
5. Repeat from step 3
-/
def minimizeMoves (grid : Array (Array Char)) : Int := Id.run do
    let shelters := findShelters grid
    for s in shelters do
        sorry
    0

public def Day10.lean (data : Array String) : (String × String) :=
    let grid := data.map fun (x) => x.toSlice.chars.toArray
    (toString (minimizeMoves grid), "")
