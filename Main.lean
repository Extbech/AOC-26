import AOC26.Day1
import AOC26.Day2
import AOC26.Day3
import AOC26.Day4
import AOC26.Day5
import AOC26.Day6
import AOC26.Day7
import AOC26.Day8
import AOC26.Day9
import AOC26.Day10
import AOC26.Day11
import AOC26.Day12
import Std

def sol (day: Nat): Option (Array String → String × String) :=
  match day with
  | 1 => some Day1.sol
  | 2 => some Day2.sol
  | 3 => some Day3.sol
  | 4 => some Day4.sol
  | 5 => some Day5.sol
  | 6 => some Day6.sol
  | 7 => some Day7.sol
  | 8 => some Day8.sol
  | 9 => some Day9.sol
  | 10 => some Day10.sol
  | 11 => some Day11.sol
  | 12 => some Day12.sol
  | _ => none

/--
  Parses command line arguments to check if a specific day and part should be executed.
-/
def parse_args (args: List String) (day: Nat): Bool :=
  match args with
  | [] => false
  | arg::args =>
    let option := (arg.split (':')).toArray
    let day' := String.Slice.toNat! option[0]!
    if day' = day then
      true
    else
      parse_args args day

def main (args: List String) : IO Unit := do
  let should_run := match args with
  | [] => (fun _ => true)
  | args => parse_args args
  for day in List.range' 1 13 do
    if let some sol := sol day then
      if !should_run day then
        continue
      let fp := System.mkFilePath ["data", s!"day{day}.txt"]
      let data <- IO.FS.lines fp
      let (sol1, sol2) := sol data
      println! s!"day {day}: p1 = ({sol1}), p2 = ({sol2})"
