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

/--
## TODO
- A is +40,-30 from B --> B is -40,+30 from A
- A is between B and C --> A = (B+C) / 2 --> 2A = B+C --> B = 2A-C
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
  let (operation, value) := match map[id]? with
    | some result => result
    | none => findAndFlipInstruction map id
  match operation with
    | "=" => return (((value.split ',').toList[0]!.toString).toInt!, ((value.split ',').toList[1]!.toString).toInt!)
    | "between" => (
      let coord1 := recurseInstructions map (value.split ',').toList[0]!.toString
      let coord2 := recurseInstructions map (value.split ',').toList[1]!.toString
      return ((coord1.1 + coord2.1) / 2, (coord1.2 + coord2.2) / 2)
    )
    | "between_flipped" => (
      let coord1 := recurseInstructions map (value.split ',').toList[0]!.toString
      let coord2 := recurseInstructions map (value.split ',').toList[1]!.toString
      return (( 2* coord1.1) - coord2.1, (2 * coord1.2) - coord2.2 / 2)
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
def findCords (data : Array String) (id: String) : String := Id.run do
  let mut map: Std.HashMap String (String × String) := {}
  map <- data.foldl (fun (mappy: Std.HashMap String (String × String )) v => mappy.insert (parseLine v).1 (parseLine v).2) map
  toString (recurseInstructions map id)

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
