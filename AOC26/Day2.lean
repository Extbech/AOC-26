module

import Std

def count (points : List Nat) : Nat :=
  let zip := points.zip (points.drop 1)
  let σ := 0
  zip.foldl (fun σ ζ =>
    match decide (ζ.1 < ζ.2) with
    | true => σ + ( ζ.2 - ζ.1 )
    | false => σ + ( 6 - ( ζ.1 - ζ.2 ))
  ) σ

public def Day2.sol (data: Array String) : Int × Int :=
  let ε := "r".append data[0]!
  let γ := ε.toSlice.chars.map (fun x =>
    match x with
      | 'r' => 1
      | 'o' => 2
      | 'y' => 3
      | 'g' => 4
      | 'b' => 5
      | 'v' => 6
      | _ => panic! "Unknown character"
    )
  ( count γ.toList, count (γ.toList.mergeSort ( le := fun (α) (β) => α > β)) )
