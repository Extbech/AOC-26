module

import Std



def scan_barcode (barcode: List Char ) : Int := Id.run do
  let charset: List (Nat × Char) := barcode.zipIdx.filterMap ( fun (x, i) =>
    if x != '?' then
      some (i, x)
    else
      none
  )
  if barcode.isEmpty then
    return 1

  for period in [1:barcode.length + 1] do
    let mut slots : Std.HashMap Nat Char := {}
    let mut compatible := true
    for (i, c) in charset do
      let slot := i % period
      match slots[slot]? with
      | some existing =>
        if existing != c then
          compatible := false
          break
      | none => slots := slots.insert slot c
    if compatible then
      return period
  return barcode.length


def count ( lines: Array ( List Char ) ) : Int :=
  (lines.map scan_barcode).sum



public def Day4.sol ( data : Array String) : String × String :=
  (toString (data.map String.toList |> count), toString (data.toList.flatMap String.toList |> scan_barcode))


#eval Day4.sol #["??bg?v??"]
