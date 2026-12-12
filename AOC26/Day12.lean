module

import Std

/--
Can be used to represent both the recursive and mundane grid
-/
def Grid := Array (Array Char)

/--
A representation of all the data used for this task.
The map the form `roomID: (recurseMode, mundaneMode)`
-/
def Rooms := Std.HashMap Char (Grid × Grid)


def getRooms (data : Array String) : Rooms := Id.run do
  let mut rooms : Rooms := ({ inner := {}})
  let mut key: Option Char := none
  let mut recurse_grid: Grid := #[]
  let mut mundane_grid: Grid := #[]
  for line in data do
    if line.contains "Room" then
      match key with
        | some (k) =>
            rooms <- rooms.insert k (recurse_grid, mundane_grid)
            recurse_grid <- #[]
            mundane_grid <- #[]
        | none => ()
      key <- some (line.chars.drop 6).toArray[0]!
      continue
    if line.contains "#" then
      mundane_grid <- mundane_grid.push line.chars.toArray
    if !line.isEmpty then
      recurse_grid <- recurse_grid.push line.chars.toArray
  rooms.insert key.get! (recurse_grid, mundane_grid)


def solve (data : Array String) : Int := Id.run do
  let rooms: Rooms := getRooms data
  0

public def Day13.sol ( data : Array String) : String × String :=
  ("", "")


#eval getRooms #[
  "Room \"T\":",
  "",
  "92tt9",
  "2929t",
  "TTt2T",
  "ttt29",
  "99t9t",
  "",
  "##.##",
  "##..#",
  "..#..",
  "#...#",
  "##.##",
  "",
  "",
  "Room \"t\":",
  "",
  "t9tt9",
  "9t2tt",
  "t9t9t",
  "tt22t",
  "9tt29",
  "",
  "##.##",
  "##..#",
  "..#..",
  "#..##",
  "##.##",
  "",
  "",
  "Room \"9\":",
  "",
  "92229",
  "ttt9t",
  "t2ttt",
  "t9t29",
  "9tt9t",
  "",
  "##.##",
  "###.#",
  "..#..",
  "#.###",
  "##.##",
  "",
  "",
  "Room \"2\":",
  "",
  "92299",
  "222t2",
  "222t2",
  "9t222",
  "29229",
  "",
  "##.##",
  "#..##",
  "..#..",
  "##..#",
  "##.##",
]
