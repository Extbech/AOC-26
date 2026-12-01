import AOC26
import Std

def read_data (fp: System.FilePath) : IO (Array Int) := do
  let lines <- IO.FS.lines (fp)
  pure ( lines.map String.toInt! )

/--
Returns the Greatest × leastest
-/
def count (nums: Array Int): Int × Int :=
  let mappy: Std.HashMap Int Int := {}
  let m := nums.foldl (fun (mappy: Std.HashMap Int Int) z => mappy.insert z ( (mappy.getD z 0) + 1 )) mappy
  let r := m.toArray.mergeSort ( le := fun (_, b) (_, d) => d < b)
  let len := r.size
  (r[0]!.1 * r[1]!.1 * r[2]!.1, r[len-1]!.1 * r[len-2]!.1 * r[len-3]!.1)


def main : IO Unit := do
  let fp := System.mkFilePath ["data", "day1.txt"]
  let data <- read_data fp
  let (γ, Γ) := count data
  println! s!"Greatest p1 (γ) = ({γ}), Leastest p2 (Γ) = ({Γ})"
