module


def condition (x : Option String.Slice) (acc: Int) : Bool :=
  match x with
    | none => true
    | some (s) =>
      if s.contains "<" then
        acc < (s.split " < ").toArray[1]!.toInt!
      else
        acc > (s.split " > ").toArray[1]!.toInt!

def applyInstruction (acc: Int) (x : String) : Int :=
  if x.contains "+" then
    acc + (x.split " + ").toArray[1]!.toInt!
  else
    (x.split " - ").toArray[0]!.toInt! - acc

def readInstructions (instructions : Array String) (start: Int) : Int :=
  instructions.foldl (fun (acc i) => (
    if condition (i.split " if ").toArray[1]? acc then
      let str :=  toString (i.dropPrefix "acc = ")
      let str1 := toString (str.split " if ").toArray[0]!
      applyInstruction acc str1
    else
      acc
    )
  ) start



def readInstructionsV2 (instructions : Array String) (start: Int) : Int :=
  sorry


public def Day11.sol ( data : Array String) : String × String :=
  (toString (readInstructions data 2026), toString (readInstructionsV2 data.reverse 2026))



#eval Day11.sol #[
  "acc = acc + 48 if acc < 460",
  "acc = 1538 - acc",
  "acc = 2109 - acc if acc > 1055",
  "acc = acc + 513",
  "acc = acc + -8 if acc > 1554",
  "acc = 3937 - acc",
  "acc = 4773 - acc if acc > 2385",
  "acc = acc + 1 if acc > 2380",
  "acc = 4765 - acc if acc < 2382",
  "acc = acc + -1 if acc < 2384",
  "acc = 4769 - acc if acc < 2385",
  "acc = acc + -359",
]
