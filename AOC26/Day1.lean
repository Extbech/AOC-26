module

import Std

/--
Returns the Greatest × leastest
-/
def count (nums: Array Int): Int × Int :=
  let mappy: Std.HashMap Int Int := {}
  let m := nums.foldl (fun (mappy: Std.HashMap Int Int) z => mappy.insert z ( (mappy.getD z 0) + 1 )) mappy
  let r := m.toArray.mergeSort ( le := fun (_, b) (_, d) => d < b)
  let len := r.size
  (r[0]!.1 * r[1]!.1 * r[2]!.1, r[len-1]!.1 * r[len-2]!.1 * r[len-3]!.1)

public def Day1.sol (data: Array String) : String × String :=
  let (a, b) := data.map String.toInt! |> count
  (toString a, toString b)
