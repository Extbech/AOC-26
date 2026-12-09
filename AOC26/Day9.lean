module

inductive ConnectionType where
  | Vertical | Horizontal | TopAndLeft | TopAndRight | BotAndLeft | BotAndRight | Obstruction | Damaged
  deriving Repr, DecidableEq, Inhabited


def toConnectionType (c: Char) : ConnectionType :=
  match c with
    | '|' => ConnectionType.Vertical
    | '-' => ConnectionType.Horizontal
    | 'F' => ConnectionType.BotAndRight
    | '7' => ConnectionType.BotAndLeft
    | 'L' => ConnectionType.TopAndRight
    | 'J' => ConnectionType.TopAndLeft
    | '.' => ConnectionType.Damaged
    | '#' => ConnectionType.Obstruction
    | _ => unreachable!

def fromConnectionType (c: ConnectionType) : Char :=
  match c with
    | .Vertical => '|'
    | .Horizontal => '-'
    | .BotAndRight => 'F'
    | .BotAndLeft => '7'
    | .TopAndRight => 'L'
    | .TopAndLeft => 'J'
    | .Damaged => '.'
    | .Obstruction => '#'

def getConnectionBaseScore (connection : ConnectionType) (x : Nat) (y : Nat) : Nat :=
  let base := match connection with
    | .Vertical => 2
    | .Horizontal => 3
    | .BotAndRight => 5
    | .BotAndLeft => 7
    | .TopAndRight => 11
    | .TopAndLeft => 13
    | _ => 0
  base * (1 + (x * 1000) + y)

/--
## TODO

seems like a drag to write out tbh...
-/
def findConnectionType (grid : Array (Array ConnectionType)) (x : Nat) (y : Nat) : Option ConnectionType :=
 sorry


def calculateBoard (grid: Array (Array ConnectionType)) : Nat :=
  grid.zipIdx.foldl (
    fun (score row) => score + (row.1.zipIdx.map (
      fun (x) => getConnectionBaseScore x.1 x.2 row.2
    )).sum
  ) 0

public def Day9.sol ( data : Array String ) : String × String :=
  let data := data.map fun (x) => x.toSlice.chars.toArray.map toConnectionType
  (toString (calculateBoard data), "")

#eval Day9.sol #[
  "F-7",
  "|#|",
  "L-J"
]
