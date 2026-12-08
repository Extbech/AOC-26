module


def crackPassword (seed : String) (ps: Nat) (pl: Nat) : String := Id.run do
  let mut n := 0
  let mut seed := seed
  while seed.length < ps + pl do
    let next := String.ofList ((seed.drop n).take (n + 1)).revChars.toList
    seed <- seed ++ next
    n <- n + 1

  ((seed.drop (ps - 1)).take (pl)).toString


def crackPasswordV2 (seed: String) (ps : Nat) (pl : Nat) : String := Id.run do
  let mut n := 0
  let mut num := seed.length
  while num < ps do
    n <- n + 1
    num <- num + n

  let Δ := num - (ps + pl) + 1
  String.ofList (crackPassword seed (n + Δ) pl).revChars.toList


public def Day8.sol ( data : Array String ) : String × String :=
  let parts := data.map fun (x) => ((x.split ": ").map toString).toList[1]!
  (
    crackPassword parts[0]! parts[1]!.toNat! parts[2]!.toNat!,
    crackPasswordV2 parts[0]! (parts[1]!.toNat! + 10^14) parts[2]!.toNat!
  )
