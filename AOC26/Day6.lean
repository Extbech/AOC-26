module

import Std

/--
Parses a line of text of form: `"7 - 8, 11, 27"` ⇒  `(7, [8, 11, 27])`
-/
def parseLine (line : String) : Int × List Int := Id.run do
  let parts := (line.split ',').toList
  let node := (parts[0]!.split '-').toList[0]!.toInt!
  let mut connections := [(parts[0]!.split '-').toList[1]!.toInt!]
  for i in [1:parts.length] do
    connections := connections.insert parts[i]!.toInt!

  (node, connections)

#print List

def buildGraph (data: Array String) : Std.HashMap Int (List Int) := Id.run do
  let mut map: Std.HashMap Int (List Int)  := {}
  for line in data do
    let (node, connection) := parseLine line
    map := map.insert node ((map.getD node []) ++ connection)
    for c in connection do
      map := map.insert c ((map.getD c []).insert node)
  map

-- #["7-8", "6-9,8", "1-4,6", "5-7,6,2", "9-2,4", "3-1", "8-3"]

def BFS (map: Std.HashMap Int (List Int)) (visited: Std.HashSet Int): Int := Id.run do
  let mut node := visited.toArray[0]!
  let mut visited := visited
  while visited.size ≠ map.size do
    let mut temp_visited := {}
    for n in visited do
      for other in map[n]! do
        if other ∉ visited then
          node <- other
          temp_visited <- temp_visited.insert other
    visited <- visited.union temp_visited
  node

/--
Create a graph / grid to be able to find center ?

- A node with 2 connections => Corner
- A node with 3 connections => Edge
- A node with 4 connections => Content

Can start by placing corners than fill the edges and the iteratively add the contents inside and
grow the grid until all nodes have been placed. Once grid has been created fetch center.
-/
def findCenter (data : Array String ) : Int := Id.run do
  let map := buildGraph data
  let corners := (map.iter.filter  fun (_, v) => v.length == 2)
    |>.map (fun (n, _) => n)
    |>.toList
  match corners with
  | c1 :: c2 :: c3 :: c4 :: [] => (
    BFS map {c1, c2, c3, c4}
  )
  | _ => unreachable!

public def Day6.sol ( data : Array String ) : Int × Int :=
  (findCenter data, 0)

#eval Day6.sol #["7-8", "6-9,8", "1-4,6", "5-7,6,2", "9-2,4", "3-1", "8-3"]
#eval parseLine "5-7,6,2"
