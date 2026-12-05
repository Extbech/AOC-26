module
import Std



/--
## TODO
Apply the button press to the value given and return the new value.
-/
def apply_button (value: Nat) (button : String) : Nat :=
  match button with
    | "[]" => value * 2
    | _ => 1

/--
## TODO
Recursively search through the options and populate values set.
Once all options are exhausted return set sum
-/
def search (buttons : List Nat) (values: Std.HashSet Nat) (depth: Nat) : Int :=
  0


/--
## TODO
call recurse and return answer to caller
-/
def count (points : List Nat) : Nat :=
  0



public def Day5.sol (data: Array String) : Int × Int :=
  (0, 0)


-- should evaluate to 4268
#eval Day5.sol #["[9] [*9] [/2] [1->9] [oct] [bksp]"]
