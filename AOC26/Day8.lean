module

/--
## TODO

- seed: abcde
- password start: 80
- paswsword length: 8

String Length:

**StringLength = |S| + ∑ Nᵢ, where |S| = seed length, N = Step**

Solve for N steps given:

**|S| + ∑ Nᵢ ≥ |P| + Pₛ**
-/
def crackPassword (seed : String) (ps: Nat) (pl: Nat) : String := Id.run do
  let mut n := 0
  let mut seed := seed
  while seed.length <= ps + pl do
    let next := String.ofList ((seed.drop n).take (n + 1)).revChars.toList
    seed <- seed ++ next
    n <- n + 1

  ((seed.drop (ps - 1)).take (pl)).toString


/--
## TODO
**PS is in the order of 10^14**
-/
def crackPAsswordV2 (seed: String) (ps : Nat) (pl : Nat) : String := sorry


public def Day8.sol ( data : Array String ) : String × String :=
  let parts := data.map fun (x) => ((x.split ": ").map toString).toList[1]!
  let p2 := 10^14
  (crackPassword parts[0]! parts[1]!.toNat! parts[2]!.toNat!, "")



#eval Day8.sol #["Seed: abcde",
"Password start: 60",
"Password length: 8"]
