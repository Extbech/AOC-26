module

import Std

open Classical


def findSheltersPure (grid : Array (Array Char)) : Array (Nat × Nat) :=
    (grid.zipIdx.map fun (row, y) => row.zipIdx.filterMap fun (el, x) => (
        if el == 'S' then
            some (x, y)
        else
            none
    )).flatten

/-! ## BFS implementation -/

abbrev Pos := Nat × Nat

def isOpen (grid : Array (Array Char)) (c : Pos) : Bool :=
    decide (c.2 < grid.size) && decide (c.1 < grid[c.2]!.size) && grid[c.2]![c.1]! != '#'

def isRobot (grid : Array (Array Char)) (c : Pos) : Bool :=
    isOpen grid c && grid[c.2]![c.1]! == '@'

def nbrs (c : Pos) : List Pos :=
    [(c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 - 1, c.2), (c.1, c.2 - 1)]

def allCells (grid : Array (Array Char)) : List Pos :=
    (List.range grid.size).flatMap fun y => (List.range grid[y]!.size).map fun x => (x, y)

/-- Discover candidate `n` at distance `k + 1` if it is open and unvisited. -/
def visit (grid : Array (Array Char)) (k : Nat)
        (st : List Pos × Std.HashMap Pos Nat) (n : Pos) : List Pos × Std.HashMap Pos Nat :=
    if isOpen grid n && !st.2.contains n then (n :: st.1, st.2.insert n (k + 1)) else st

/-- Expand the frontier (all cells at distance `k`) by one layer. -/
def bfsStep (grid : Array (Array Char)) (k : Nat) (frontier : List Pos)
        (dist : Std.HashMap Pos Nat) : List Pos × Std.HashMap Pos Nat :=
    (frontier.flatMap nbrs).foldl (visit grid k) ([], dist)

/-- Number of cells of the grid not yet visited (termination measure only). -/
def unvisited (grid : Array (Array Char)) (dist : Std.HashMap Pos Nat) : Nat :=
    ((allCells grid).filter fun c => !dist.contains c).length

theorem visit_fold (grid : Array (Array Char)) (k : Nat) :
    ∀ (C nf0 : List Pos) (m0 : Std.HashMap Pos Nat),
    (∀ c, (C.foldl (visit grid k) (nf0, m0)).2[c]? =
        (m0[c]?).or (if c ∈ C ∧ isOpen grid c = true then some (k + 1) else none)) ∧
    (∀ c, c ∈ (C.foldl (visit grid k) (nf0, m0)).1 ↔
        c ∈ nf0 ∨ (c ∈ C ∧ isOpen grid c = true ∧ m0[c]? = none)) := by
    intro C
    induction C with
    | nil => intro nf0 m0; simp
    | cons a C ih =>
        intro nf0 m0
        simp only [List.foldl_cons, visit]
        by_cases ha : isOpen grid a = true ∧ m0[a]? = none
        · have hc : (isOpen grid a && !m0.contains a) = true := by
              simp [ha.1, Std.HashMap.contains_eq_isSome_getElem?, ha.2]
          simp only [hc, ↓reduceIte]
          obtain ⟨ih1, ih2⟩ := ih (a :: nf0) (m0.insert a (k + 1))
          refine ⟨fun c => ?_, fun c => ?_⟩
          · rw [ih1, Std.HashMap.getElem?_insert]
            by_cases hca : a = c
            · subst hca; simp [ha.1, ha.2]
            · have : (a == c) = false := by simpa using hca
              simp [this, Ne.symm hca]
          · rw [ih2, Std.HashMap.getElem?_insert]
            by_cases hca : a = c
            · subst hca; simp [ha.1, Std.HashMap.mem_iff_isSome_getElem?, ha.2]
            · have : (a == c) = false := by simpa using hca
              simp [this, Ne.symm hca]
        · have hc : ¬ (isOpen grid a && !m0.contains a) = true := by
              intro h
              apply ha
              cases hm : m0[a]? <;> simp_all [Std.HashMap.contains_eq_isSome_getElem?]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ih1, ih2⟩ := ih nf0 m0
          refine ⟨fun c => ?_, fun c => ?_⟩
          · rw [ih1]
            by_cases hca : c = a
            · subst hca
              by_cases ho : isOpen grid c = true
              · have : m0[c]? ≠ none := fun h => ha ⟨ho, h⟩
                obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp this
                simp [hv]
              · simp [ho]
            · simp [hca]
          · rw [ih2]
            by_cases hca : c = a
            · subst hca; simp at ha; grind
            · simp [hca]

theorem filter_length_le {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) →
    (l.filter q).length ≤ (l.filter p).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        intro hle
        have h := ih (fun x hx => hle x (by simp [hx]))
        have ha := hle a (by simp)
        cases hq : q a <;> cases hp : p a <;> simp_all <;> omega

theorem filter_length_lt {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) → (∃ x ∈ l, p x = true ∧ q x = false) →
    (l.filter q).length < (l.filter p).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        intro hle hex
        have hle' : ∀ x ∈ l, q x = true → p x = true := fun x hx => hle x (by simp [hx])
        have hmono := filter_length_le p q l hle'
        have ha := hle a (by simp)
        by_cases hw : p a = true ∧ q a = false
        · simp [hw.1, hw.2]; omega
        · have hex' : ∃ x ∈ l, p x = true ∧ q x = false := by
              obtain ⟨x, hx, h⟩ := hex
              rcases List.mem_cons.mp hx with rfl | hx
              · exact absurd h hw
              · exact ⟨x, hx, h⟩
          have := ih hle' hex'
          cases hq : q a <;> cases hp : p a <;> simp_all <;> omega

theorem mem_allCells (grid : Array (Array Char)) (c : Pos) (h : isOpen grid c = true) :
    c ∈ allCells grid := by
    simp only [isOpen, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [allCells, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨c.2, h.1.1, c.1, h.1.2, rfl⟩

theorem bfsStep_decreases (grid : Array (Array Char)) (k : Nat) (F : List Pos)
        (M : Std.HashMap Pos Nat) (h : ¬ (bfsStep grid k F M).1 = []) :
        unvisited grid (bfsStep grid k F M).2 < unvisited grid M := by
    unfold bfsStep at *
    obtain ⟨h1, h2⟩ := visit_fold grid k (F.flatMap nbrs) [] M
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
    have hc' := (h2 c).mp hc
    simp only [List.not_mem_nil, false_or] at hc'
    apply filter_length_lt
    · intro x _ hx
      simp only [Bool.not_eq_true', Std.HashMap.contains_eq_isSome_getElem?,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hx ⊢
      have := h1 x
      rw [hx] at this
      cases hm : M[x]? with
      | none => rfl
      | some v => rw [hm] at this; simp at this
    · refine ⟨c, mem_allCells grid c hc'.2.1, ?_, ?_⟩
      · simp [Std.HashMap.contains_eq_isSome_getElem?, hc'.2.2]
      · have := h1 c
        simp [Std.HashMap.contains_eq_isSome_getElem?, this, hc'.2.2, hc'.1, hc'.2.1]

def bfsLoop (grid : Array (Array Char)) (k : Nat) (frontier : List Pos)
        (dist : Std.HashMap Pos Nat) : Std.HashMap Pos Nat :=
    let r := bfsStep grid k frontier dist
    if h : r.1 = [] then r.2 else bfsLoop grid (k + 1) r.1 r.2
termination_by unvisited grid dist
decreasing_by exact bfsStep_decreases grid k frontier dist h

def robots (grid : Array (Array Char)) : List Pos :=
    (allCells grid).filter (isRobot grid)

def robotDistances (grid : Array (Array Char)) : Std.HashMap Pos Nat :=
    let rs := robots grid
    bfsLoop grid 0 rs (rs.foldl (fun m c => m.insert c 0) {})

def minimizeMoves (grid : Array (Array Char)) : Int :=
    let distances := robotDistances grid
    Int.ofNat ((findSheltersPure grid).map (distances.getD · 0)).sum

def splitGrids (data : Array String) : Array (Array String) := Id.run do
    let mut grids := #[]
    let mut current := #[]
    for line in data do
        if line.isEmpty then
            if !current.isEmpty then
                grids := grids.push current
                current := #[]
        else
            current := current.push line
    if !current.isEmpty then
        grids := grids.push current
    return grids

public def Day10.sol (data : Array String) : (String × String) :=
    let totals := (splitGrids data).map fun rows =>
        minimizeMoves (rows.map fun line => line.toSlice.chars.toArray)
    (toString totals.prod, "")



/-!
# Theorem maxing
-/
def SquaredDistance (p q: Nat × Nat) : Nat :=
    ((p.1 - q.1:Int)^2 + (p.2 - q.2:Int)^2).toNat


/--
For all points in Path: Pᵢ = Pᵢ - Pᵢ₋₁ = 1
-/
def Path := {P : (Array (Nat × Nat)) // P.size > 0 ∧ ∀ i, i > 0 ∧ i < P.size -> SquaredDistance P[i]! P[i - 1]! == 1 }


/--
A valid path start at A shelter and has last position on a robot in the grid.
And only traverse through valid squares (no obstacles.)
-/
def ValidPath (grid : Array (Array Char)) (path : Path) : Prop := ∀ (i : Nat), i < path.1.size ->
    let p := path.1[i]!
    let p_start := path.1[0]!
    let p_end := path.1[path.1.size - 1]!
    #[p, p_start, p_end].all (fun (p_all) =>
        p_all.2 < grid.size ∧ grid[p_all.2]!.size > p_all.1) ∧
    grid[p.2]![p.1]! != '#' ∧ grid[p_start.2]![p_start.1]! == 'S' ∧ grid[p_end.2]![p_end.1]! == '@'


def ShortesPath (grid : Array (Array Char)) (path : Path) : Prop := ∀ (other_p : Path), ValidPath grid other_p ->
    if ValidPath grid path then
        path.1[0]? = other_p.1[0]? → path.1.size ≤ other_p.1.size
    else
        False

def sumPaths (paths: Array Path) : Nat :=
    (paths.map fun (x) => x.1.size - 1).sum

/-! ## Correctness of the BFS -/

/-- `Reach grid k c`: there is a walk of exactly `k` unit steps through open cells from a robot to `c`. -/
inductive Reach (grid : Array (Array Char)) : Nat → Pos → Prop
    | base {c : Pos} : isRobot grid c = true → Reach grid 0 c
    | step {k : Nat} {c n : Pos} : Reach grid k c → n ∈ nbrs c → n ≠ c → isOpen grid n = true →
        Reach grid (k + 1) n

/-- `d` is the exact (shortest) distance from any robot to `c`. -/
def Dist (grid : Array (Array Char)) (c : Pos) (d : Nat) : Prop :=
    Reach grid d c ∧ ∀ j < d, ¬ Reach grid j c

theorem Dist.unique {grid c a b} (ha : Dist grid c a) (hb : Dist grid c b) : a = b := by
    have h1 := Nat.not_lt.mp (fun h => ha.2 b h hb.1)
    have h2 := Nat.not_lt.mp (fun h => hb.2 a h ha.1)
    omega

theorem Reach.exists_dist {grid c} : ∀ j, Reach grid j c → ∃ d ≤ j, Dist grid c d := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
        intro hj
        by_cases h : ∃ i < j, Reach grid i c
        · obtain ⟨i, hi, hr⟩ := h
          obtain ⟨d, hd, hD⟩ := ih i hi hr
          exact ⟨d, by omega, hD⟩
        · exact ⟨j, Nat.le_refl _, hj, fun i hi hr => h ⟨i, hi, hr⟩⟩

theorem Dist.pred {grid c k} (h : Dist grid c (k + 1)) :
        ∃ p, Dist grid p k ∧ c ∈ nbrs p ∧ c ≠ p ∧ isOpen grid c = true := by
    obtain ⟨hr, hmin⟩ := h
    cases hr with
    | step hp hn hne ho =>
        exact ⟨_, ⟨hp, fun j hj hrj => hmin (j + 1) (by omega) (Reach.step hrj hn hne ho)⟩,
            hn, hne, ho⟩

theorem Dist.descend {grid} : ∀ D c, Dist grid c D → ∀ m ≤ D, ∃ q, Dist grid q m := by
    intro D
    induction D with
    | zero =>
        intro c h m hm
        have : m = 0 := by omega
        subst this
        exact ⟨c, h⟩
    | succ D ih =>
        intro c h m hm
        by_cases hmD : m = D + 1
        · subst hmD; exact ⟨c, h⟩
        · obtain ⟨p, hp, -⟩ := h.pred
          exact ih p hp m (by omega)

/-- Invariant of the BFS at layer `k` with frontier `F` and distance map `M`. -/
structure BfsInv (grid : Array (Array Char)) (k : Nat) (F : List Pos) (M : Std.HashMap Pos Nat) :
        Prop where
    exact : ∀ c d, M[c]? = some d → d ≤ k ∧ Dist grid c d
    complete : ∀ c j, j ≤ k → Reach grid j c → M[c]? ≠ none
    frontier : ∀ c, c ∈ F ↔ M[c]? = some k

theorem BfsInv.step {grid k F M} (h : BfsInv grid k F M) :
        BfsInv grid (k + 1) (bfsStep grid k F M).1 (bfsStep grid k F M).2 := by
    unfold bfsStep
    obtain ⟨h1, h2⟩ := visit_fold grid k (F.flatMap nbrs) [] M
    constructor
    · intro c d hcd
      rw [h1] at hcd
      cases hm : M[c]? with
      | some v =>
          rw [hm] at hcd
          simp at hcd
          subst hcd
          have := h.exact c v hm
          exact ⟨by omega, this.2⟩
      | none =>
          rw [hm] at hcd
          simp only [Option.none_or] at hcd
          split at hcd
          · next hc =>
              simp at hcd
              subst hcd
              obtain ⟨hC, ho⟩ := hc
              rw [List.mem_flatMap] at hC
              obtain ⟨f, hf, hcf⟩ := hC
              have hfk := (h.frontier f).mp hf
              have hdf := (h.exact f k hfk).2
              have hne : c ≠ f := by
                  rintro rfl
                  rw [hm] at hfk
                  cases hfk
              exact ⟨Nat.le_refl _, Reach.step hdf.1 hcf hne ho,
                  fun j hj hrj => h.complete c j (by omega) hrj hm⟩
          · simp at hcd
    · intro c j hj hr
      rw [h1]
      cases hm : M[c]? with
      | some v => simp
      | none =>
          simp only [Option.none_or]
          have hjk : j = k + 1 := by
              rcases Nat.lt_or_ge j (k + 1) with hlt | hge
              · exact absurd hm (h.complete c j (by omega) hr)
              · omega
          subst hjk
          cases hr with
          | step hp hn hne ho =>
              rename_i p
              have hpM := h.complete p k (Nat.le_refl _) hp
              obtain ⟨dp, hdp⟩ := Option.ne_none_iff_exists'.mp hpM
              obtain ⟨hdpk, hDp⟩ := h.exact p dp hdp
              have : dp = k := by
                  rcases Nat.lt_or_ge dp k with hlt | hge
                  · exact absurd hm (h.complete c (dp + 1) (by omega) (Reach.step hDp.1 hn hne ho))
                  · omega
              subst this
              have hpF := (h.frontier p).mpr hdp
              have : c ∈ F.flatMap nbrs := List.mem_flatMap.mpr ⟨p, hpF, hn⟩
              simp [this, ho]
    · intro c
      rw [h2, h1]
      simp only [List.not_mem_nil, false_or]
      cases hm : M[c]? with
      | some v =>
          have := (h.exact c v hm).1
          simp
          omega
      | none =>
          simp only [Option.none_or]
          split
          · next hx => simp [hx]
          · next hx => simpa using hx

theorem BfsInv.final {grid k M} (h : BfsInv grid k [] M) (c : Pos) :
        (∀ d, M[c]? = some d → Dist grid c d) ∧ (∀ j, Reach grid j c → M[c]? ≠ none) := by
    refine ⟨fun d hd => (h.exact c d hd).2, fun j hj => ?_⟩
    obtain ⟨D, -, hD⟩ := Reach.exists_dist j hj
    rcases Nat.lt_or_ge k D with hlt | hge
    · obtain ⟨q, hq⟩ := Dist.descend D c hD (k + 1) hlt
      obtain ⟨p, hp, -⟩ := hq.pred
      have hpM := h.complete p k (Nat.le_refl _) hp.1
      obtain ⟨dp, hdp⟩ := Option.ne_none_iff_exists'.mp hpM
      have := Dist.unique (h.exact p dp hdp).2 hp
      subst this
      exact absurd ((h.frontier p).mpr hdp) List.not_mem_nil
    · exact h.complete c D hge hD.1

theorem bfsLoop_correct (grid : Array (Array Char)) :
        ∀ n k F M, unvisited grid M = n → BfsInv grid k F M → ∀ c,
        (∀ d, (bfsLoop grid k F M)[c]? = some d → Dist grid c d) ∧
        (∀ j, Reach grid j c → (bfsLoop grid k F M)[c]? ≠ none) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
        intro k F M hn hinv
        rw [bfsLoop]
        split
        · next h =>
            have := hinv.step
            rw [h] at this
            exact this.final
        · next h =>
            exact ih _ (hn ▸ bfsStep_decreases grid k F M h) (k + 1) _ _ rfl hinv.step

theorem init_fold : ∀ (l : List Pos) (m : Std.HashMap Pos Nat) (c : Pos),
        (l.foldl (fun m c => m.insert c 0) m)[c]? = if c ∈ l then some 0 else m[c]? := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        intro m c
        simp only [List.foldl_cons, ih, Std.HashMap.getElem?_insert, List.mem_cons]
        by_cases hca : c = a
        · subst hca; simp
        · have : (a == c) = false := by simpa using Ne.symm hca
          simp [hca, this]

theorem isRobot_isOpen {grid c} (h : isRobot grid c = true) : isOpen grid c = true := by
    simp only [isRobot, Bool.and_eq_true] at h
    exact h.1

theorem inv_init (grid : Array (Array Char)) :
        BfsInv grid 0 (robots grid) ((robots grid).foldl (fun m c => m.insert c 0) {}) := by
    constructor
    · intro c d hcd
      rw [init_fold] at hcd
      split at hcd
      · next hc =>
          simp at hcd
          subst hcd
          simp only [robots, List.mem_filter] at hc
          exact ⟨Nat.le_refl _, Reach.base hc.2, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · simp at hcd
    · intro c j hj hr
      have : j = 0 := by omega
      subst this
      cases hr with
      | base hrob =>
          rw [init_fold]
          have : c ∈ robots grid := by
              simp only [robots, List.mem_filter]
              exact ⟨mem_allCells grid c (isRobot_isOpen hrob), hrob⟩
          simp [this]
    · intro c
      rw [init_fold]
      split <;> simp_all

theorem robotDistances_correct (grid : Array (Array Char)) (c : Pos) :
        (∀ d, (robotDistances grid)[c]? = some d → Dist grid c d) ∧
        (∀ j, Reach grid j c → (robotDistances grid)[c]? ≠ none) :=
    bfsLoop_correct grid _ 0 _ _ rfl (inv_init grid) c

/-! ## Relating `Reach` to `Path` -/

theorem mem_nbrs {p q : Pos} :
        q ∈ nbrs p ↔ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1 - 1, p.2) ∨
            q = (p.1, p.2 - 1) := by
    simp [nbrs]

theorem sqd_eq (p q : Pos) : SquaredDistance p q =
        ((p.1 : Int) - q.1).natAbs * ((p.1 : Int) - q.1).natAbs +
        ((p.2 : Int) - q.2).natAbs * ((p.2 : Int) - q.2).natAbs := by
    unfold SquaredDistance
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.pow_zero,
        Int.one_mul, Int.one_mul, ← Int.natAbs_mul_self' ((p.1 : Int) - q.1),
        ← Int.natAbs_mul_self' ((p.2 : Int) - q.2),
        ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast]

theorem sqd_one_iff (p q : Pos) : SquaredDistance p q = 1 ↔ q ∈ nbrs p ∧ q ≠ p := by
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    rw [sqd_eq, mem_nbrs]
    simp only [Prod.mk.injEq, ne_eq, not_and]
    have e1 := Nat.le_mul_self ((p1 : Int) - q1).natAbs
    have e2 := Nat.le_mul_self ((p2 : Int) - q2).natAbs
    constructor
    · intro h
      have hA : ((p1 : Int) - q1).natAbs ≤ 1 := by omega
      have hB : ((p2 : Int) - q2).natAbs ≤ 1 := by omega
      have : (((p1 : Int) - q1).natAbs = 1 ∧ ((p2 : Int) - q2).natAbs = 0) ∨
          (((p1 : Int) - q1).natAbs = 0 ∧ ((p2 : Int) - q2).natAbs = 1) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with hA | hA <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with hB | hB <;>
        rw [hA, hB] at h ⊢ <;> omega
      omega
    · intro ⟨h, hne⟩
      have : (((p1 : Int) - q1).natAbs = 1 ∧ ((p2 : Int) - q2).natAbs = 0) ∨
          (((p1 : Int) - q1).natAbs = 0 ∧ ((p2 : Int) - q2).natAbs = 1) := by omega
      rcases this with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rw [hA, hB]

theorem path_reach (grid : Array (Array Char)) (P : Path) (hv : ValidPath grid P) :
        Reach grid (P.1.size - 1) P.1[0]! := by
    obtain ⟨P, hpos, hstep⟩ := P
    have hopen : ∀ i < P.size, isOpen grid P[i]! = true := by
        intro i hi
        have := hv i hi
        simp only [gt_iff_lt, List.all_toArray, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at this
        obtain ⟨⟨⟨ha1, ha2⟩, -⟩, hn, -⟩ := this
        simp only [isOpen, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        exact ⟨⟨ha1, ha2⟩, hn⟩
    have hrob : isRobot grid P[P.size - 1]! = true := by
        have h0 := hv 0 hpos
        simp only [gt_iff_lt, List.all_toArray, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h0
        obtain ⟨⟨-, -, hb1, hb2⟩, -, -, hat⟩ := h0
        simp only [isRobot, isOpen, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
            beq_iff_eq]
        refine ⟨⟨⟨hb1, hb2⟩, ?_⟩, hat⟩
        rw [hat]
        decide
    have key : ∀ m, m < P.size → Reach grid m P[P.size - 1 - m]! := by
        intro m
        induction m with
        | zero => intro _; simpa using Reach.base hrob
        | succ m ih =>
            intro hm
            have hr := ih (by omega)
            have hs := hstep (P.size - 1 - m) ⟨by omega, by omega⟩
            simp only [beq_iff_eq, sqd_one_iff] at hs
            have : P.size - 1 - (m + 1) = P.size - 1 - m - 1 := by omega
            rw [this]
            exact Reach.step hr hs.1 hs.2 (hopen _ (by omega))
    have := key (P.size - 1) (by omega)
    simpa using this

theorem reach_list {grid : Array (Array Char)} {k : Nat} {c : Pos} (h : Reach grid k c) :
        ∃ L : List Pos, L.length = k + 1 ∧ L[0]! = c ∧ isRobot grid L[k]! = true ∧
        (∀ i < k + 1, isOpen grid L[i]! = true) ∧
        (∀ i, 0 < i → i < k + 1 → SquaredDistance L[i]! L[i - 1]! = 1) := by
    induction h with
    | base hr =>
        rename_i c
        refine ⟨[c], rfl, rfl, hr, fun i hi => ?_, fun i h1 h2 => by omega⟩
        have : i = 0 := by omega
        subst this
        exact isRobot_isOpen hr
    | step hr hn hne ho ih =>
        rename_i k c n
        obtain ⟨L, hlen, h0, hrob, hop, hsq⟩ := ih
        refine ⟨n :: L, by simp [hlen], rfl, by simpa using hrob, fun i hi => ?_, fun i h1 h2 => ?_⟩
        · rcases i with _ | i
          · simpa using ho
          · simpa using hop i (by omega)
        · rcases i with _ | _ | i
          · omega
          · simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.add_sub_cancel, h0]
            exact (sqd_one_iff c n).mpr ⟨hn, hne⟩
          · have := hsq (i + 1) (by omega) (by omega)
            simpa using this

theorem path_value (grid : Array (Array Char)) (P : Path) (hv : ValidPath grid P)
        (hs : ShortesPath grid P) : (robotDistances grid).getD P.1[0]! 0 = P.1.size - 1 := by
    have hr := path_reach grid P hv
    obtain ⟨hsound, hcomp⟩ := robotDistances_correct grid P.1[0]!
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hcomp _ hr)
    have hD := hsound d hd
    have hle : d ≤ P.1.size - 1 := Nat.not_lt.mp (fun h => hD.2 _ h hr)
    obtain ⟨L, hlen, h0, hrob, hop, hsq⟩ := reach_list hD.1
    have hS : grid[(P.1[0]!).2]![(P.1[0]!).1]! = 'S' := by
        have := hv 0 P.2.1
        simp only [gt_iff_lt, List.all_toArray, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at this
        exact this.2.2.1
    let Q : Path := ⟨L.toArray, by simp [hlen], fun i hi => by
        simpa [List.getElem!_toArray] using hsq i hi.1 (by simpa [hlen] using hi.2)⟩
    have hvQ : ValidPath grid Q := by
        intro i hi
        simp only [Q] at hi ⊢
        simp only [gt_iff_lt, List.all_toArray, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq]
        simp only [List.size_toArray, hlen, Nat.add_sub_cancel, List.getElem!_toArray] at hi ⊢
        have hoi := hop i hi
        have ho0 := hop 0 (by omega)
        have hrk := hrob
        simp only [isRobot, isOpen, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
            beq_iff_eq] at hoi ho0 hrk
        rw [h0] at ho0
        rw [h0]
        exact ⟨⟨hoi.1, ho0.1, hrk.1.1⟩, hoi.2, hS, hrk.2⟩
    have hQ := hs Q hvQ
    simp only [hv, ↓reduceIte] at hQ
    have hstart : P.1[0]? = Q.1[0]? := by
        have hP : 0 < P.1.size := P.2.1
        have hL : 0 < L.length := by omega
        rw [getElem!_pos L 0 hL, getElem!_pos P.1 0 hP] at h0
        simp only [Q, List.getElem?_toArray, Array.getElem?_eq_getElem hP,
            List.getElem?_eq_getElem hL, h0]
    have hQ := hQ hstart
    simp only [Q, List.size_toArray, hlen] at hQ
    rw [Std.HashMap.getD_eq_getD_getElem?, hd]
    simp
    omega


theorem minimizeMovesSpec ( grid : Array (Array Char) ) :
    ∀ paths: Array Path, (paths.map fun(x) => x.1[0]!) = findSheltersPure grid ∧
    (∀ path ∈ paths, ValidPath grid path ∧ ShortesPath grid path) ->
    sumPaths paths = minimizeMoves grid
 := by
    intro paths ⟨hstarts, hall⟩
    unfold minimizeMoves sumPaths
    dsimp only
    rw [← hstarts, Array.map_map, Int.ofNat_eq_natCast]
    congr 2
    apply Array.map_congr_left
    intro x hx
    simp only [Function.comp_apply]
    exact (path_value grid x (hall x hx).1 (hall x hx).2).symm
