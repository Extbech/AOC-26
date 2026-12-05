module
import Std


def replace_digit (value source target : Nat) : Nat :=
  if value == 0 then
    if source == 0 then target else 0
  else Id.run do
    let mut remaining := value
    let mut place := 1
    let mut result := 0
    while remaining > 0 do
      let digit := remaining % 10
      let replacement := if digit == source then target else digit
      result := result + place * replacement
      remaining := remaining / 10
      place := place * 10
    result

def parse_digit (digit : Char) : Nat :=
  match digit with
    | '0' => 0
    | '1' => 1
    | '2' => 2
    | '3' => 3
    | '4' => 4
    | '5' => 5
    | '6' => 6
    | '7' => 7
    | '8' => 8
    | '9' => 9
    | _ => 0

def parse_factor (chars : List Char) : Nat :=
  chars.foldl (fun result char =>
    match char with
      | '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' | '8' | '9' =>
        result * 10 + parse_digit char
      | _ => result
  ) 0

def apply_button (value: Nat) (button : String) : Nat :=
  match button.toList with
    | '[' :: 'b' :: 'k' :: 's' :: 'p' :: ']' :: [] => value / 10
    | '[' :: 'o' :: 'c' :: 't' :: ']' :: [] =>
      Id.run do
        let mut remaining := value
        let mut place := 1
        let mut result := 0
        while remaining > 0 do
          result := result + place * (remaining % 8)
          remaining := remaining / 8
          place := place * 10
        result
    | '[' :: '0' :: '-' :: '>' :: '4' :: ']' :: [] => replace_digit value 0 4
    | '[' :: '1' :: '-' :: '>' :: '9' :: ']' :: [] => replace_digit value 1 9
    | '[' :: '*' :: '9' :: ']' :: [] => value * 9
    | '[' :: '*' :: '6' :: ']' :: [] => value * 6
    | '[' :: '/' :: '2' :: ']' :: [] => value / 2
    | '[' :: '*' :: rest =>
      let factor := parse_factor rest
      if factor > 0 then value * factor else value
    | '[' :: '/' :: rest =>
      let divisor := parse_factor rest
      if divisor > 0 then value / divisor else value
    | '[' :: '0' :: ']' :: [] => value * 10
    | '[' :: '1' :: ']' :: [] => value * 10 + 1
    | '[' :: '2' :: ']' :: [] => value * 10 + 2
    | '[' :: '3' :: ']' :: [] => value * 10 + 3
    | '[' :: '4' :: ']' :: [] => value * 10 + 4
    | '[' :: '5' :: ']' :: [] => value * 10 + 5
    | '[' :: '6' :: ']' :: [] => value * 10 + 6
    | '[' :: '7' :: ']' :: [] => value * 10 + 7
    | '[' :: '8' :: ']' :: [] => value * 10 + 8
    | '[' :: '9' :: ']' :: [] => value * 10 + 9
    | _ => value

partial def search (depth: Nat) (buttons : List String) (values: Std.HashSet Nat) (current: Nat) : Std.HashSet Nat := Id.run do
  let mut values := values.insert current
  if depth == 0 then
    return values
  for b in buttons do
    values <- search (depth - 1) buttons values (apply_button current b)
  values

partial def search2 (buttons : List String) (values: Std.HashSet Nat) (current: Nat) : Std.HashSet Nat := Id.run do
  if current ∈ values ∨ current > 9999 then
    return values
  let mut values := values.insert current
  for b in buttons do
    values <- search2 buttons values (apply_button current b)
  values

def count (points : List String) : Int × Int :=
  let values := {}
  ((Int.ofNat ((search 3 points values 0).toArray).sum),
   Int.ofNat ((search2 points values 0).toArray.sum)
  )


public def Day5.sol (data: Array String) : Int × Int :=
  let buttons: List String := ((data[0]!.split Char.isWhitespace).map toString).toList
  count buttons


-- should evaluate to p1: 4268 p2: 35332647
#eval Day5.sol #["[9] [*9] [/2] [1->9] [oct] [bksp]"]
