module

import Std


/--
## TODO
-/
def parseLine ( line: String ) : String × String × String := Id.run do
  let lines := ((line.split Char.isWhitespace).map toString).toList
  match lines with
    | id :: "is" :: "at" :: coords :: [] => return (id, "=", coords)
    | id :: "is" :: "between" :: id1 :: "and" :: id2 :: [] => return (id, "between", id1 ++ "," ++ id2)
    | id :: "is" :: coords :: "from" :: id1 :: [] => return (id, coords, id1)
    | _ => unreachable!
  unreachable!


partial def recurseInstructions ( map: Std.HashMap String (String × String)) (visited : Std.HashMap String (Int × Int)) (id: String) : Int × Int := Id.run do
  if visited.contains id then
    return visited[id]!
  let (operation, value) := map[id]!
  match operation with
    | "=" => (
      let coords := (((value.split ',').toList[0]!.toString).toInt!, ((value.split ',').toList[1]!.toString).toInt!)
      let visited := visited.insert id coords
      return coords
      )
    | "between" => (
      let coord1 := recurseInstructions map visited (value.split ',').toList[0]!.toString
      let coord2 := recurseInstructions map visited (value.split ',').toList[1]!.toString
      let new := ((coord1.1 + coord2.1) / 2, (coord1.2 + coord2.2) / 2)
      let visited := visited.insert id new
      return new
    )
    | _ => (
      let coords := recurseInstructions map visited value
      let (Δx, Δy) := (((operation.split ',').toList[0]!.toString).toInt!, ((operation.split ',').toList[1]!.toString).toInt!)
      let new := (coords.1 + Δx, coords.2 + Δy)
      let visited := visited.insert id new
      return new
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
def findShovelCords (data : Array String) : String := Id.run do
  let mut map: Std.HashMap String (String × String) := {}
  let mut visited: Std.HashMap String (Int × Int) := {}
  map <- data.foldl (fun (mappy: Std.HashMap String (String × String )) v => mappy.insert (parseLine v).1 (parseLine v).2) map
  toString (recurseInstructions map visited "SHOVEL")

public def Day7.sol ( data : Array String) : String × String :=
  (findShovelCords data, "")


#eval Day7.sol #[
  "A is at 10606,13707",
  "B is +17,-161 from A",
  "C is -91,+60 from D",
  "E is at 10379,13888",
  "G is +0,-0 from H",
  "SHOVEL is between F and C",
  "F is at 9960,13817",
  "D is between E and B"
]
