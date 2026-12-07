module

/-!
# A verified solver for linear equations over ℚ

Day 7 boils down to a system of linear equations (one per coordinate), which this file solves by
Gaussian elimination:

* equations are processed one at a time; each one is first rewritten in terms of the unknowns that
  are still free, and then solved for one of them;
* the bindings are kept in *solved form* (every bound unknown is an affine expression in free
  unknowns), so setting all free unknowns to `0` yields a concrete solution, `canon`.

The main result is `solve_spec`: whenever the system has a solution, `canon (solve es)` is one.
Equations that contradict the previous ones are skipped, so `solve` still does something sensible
on inconsistent input.
-/

public section

namespace LinearSolver

attribute [local simp] Rat.add_zero Rat.zero_add

/-- A formal sum `c₁·x₁ + ⋯ + cₙ·xₙ` of named unknowns. Unknowns may repeat. -/
abbrev Terms := List (Rat × String)

/-- The affine expression `terms + const`. As an equation, it stands for `terms + const = 0`. -/
structure Lin where
  terms : Terms
  const : Rat

@[expose] def evalTerms (σ : String → Rat) : Terms → Rat
  | [] => 0
  | (c, x) :: ts => c * σ x + evalTerms σ ts

@[expose] def Lin.eval (σ : String → Rat) (e : Lin) : Rat := evalTerms σ e.terms + e.const

/-- The unknowns occurring in a formal sum. -/
@[expose] def vars (ts : Terms) : List String := ts.map (·.2)

@[simp] theorem vars_nil : vars [] = [] := rfl

@[simp] theorem vars_cons {c : Rat} {x : String} {ts : Terms} :
    vars ((c, x) :: ts) = x :: vars ts :=
  rfl

@[simp] theorem vars_append {ts us : Terms} : vars (ts ++ us) = vars ts ++ vars us :=
  List.map_append

/-! ## Operations on formal sums -/

/-- The total coefficient of `x`. -/
def coeff (x : String) : Terms → Rat
  | [] => 0
  | (c, y) :: ts => if y = x then c + coeff x ts else coeff x ts

/-- Remove every occurrence of `x`. -/
def drop (x : String) : Terms → Terms
  | [] => []
  | (c, y) :: ts => if y = x then drop x ts else (c, y) :: drop x ts

def scale (k : Rat) : Terms → Terms
  | [] => []
  | (c, y) :: ts => (k * c, y) :: scale k ts

/-- Add `c·x`, merging it into an existing `x` term if there is one. -/
def addTerm (c : Rat) (x : String) : Terms → Terms
  | [] => if c = 0 then [] else [(c, x)]
  | (d, y) :: ts =>
    if y = x then (if d + c = 0 then ts else (d + c, y) :: ts) else (d, y) :: addTerm c x ts

def normInto (acc : Terms) : Terms → Terms
  | [] => acc
  | (c, x) :: ts => normInto (addTerm c x acc) ts

/-- Merge repeated unknowns and drop zero coefficients. -/
def norm (ts : Terms) : Terms := normInto [] ts

theorem evalTerms_append (σ : String → Rat) (ts us : Terms) :
    evalTerms σ (ts ++ us) = evalTerms σ ts + evalTerms σ us := by
  induction ts with
  | nil => simp [evalTerms]
  | cons p ts ih => obtain ⟨c, x⟩ := p; simp only [List.cons_append, evalTerms, ih]; grind

theorem evalTerms_scale (σ : String → Rat) (k : Rat) (ts : Terms) :
    evalTerms σ (scale k ts) = k * evalTerms σ ts := by
  induction ts with
  | nil => simp [evalTerms, scale]
  | cons p ts ih => obtain ⟨c, x⟩ := p; simp only [evalTerms, scale, ih]; grind

theorem vars_scale (k : Rat) (ts : Terms) : vars (scale k ts) = vars ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => obtain ⟨c, x⟩ := p; simp [scale, ih]

theorem evalTerms_eq_zero {σ : String → Rat} {ts : Terms} (h : ∀ x ∈ vars ts, σ x = 0) :
    evalTerms σ ts = 0 := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨c, x⟩ := p
    simp only [vars_cons, List.mem_cons, forall_eq_or_imp] at h
    simp [evalTerms, h.1, ih h.2]

/-- Split off all `x` terms. -/
theorem evalTerms_split (σ : String → Rat) (x : String) (ts : Terms) :
    evalTerms σ ts = coeff x ts * σ x + evalTerms σ (drop x ts) := by
  induction ts with
  | nil => simp [evalTerms, coeff, drop]
  | cons p ts ih =>
    obtain ⟨c, y⟩ := p
    by_cases h : y = x
    · subst h; simp [evalTerms, coeff, drop, ih]; grind
    · simp [evalTerms, coeff, drop, h, ih]; grind

theorem mem_vars_drop {x y : String} {ts : Terms} :
    y ∈ vars (drop x ts) ↔ y ∈ vars ts ∧ y ≠ x := by
  induction ts with
  | nil => simp [drop]
  | cons p ts ih =>
    obtain ⟨c, z⟩ := p
    by_cases h : z = x
    · subst h; simp [drop, ih]; grind
    · simp [drop, h, ih]; grind

theorem length_drop_le (x : String) (ts : Terms) : (drop x ts).length ≤ ts.length := by
  induction ts with
  | nil => simp [drop]
  | cons p ts ih =>
    obtain ⟨c, z⟩ := p
    by_cases h : z = x <;> simp [drop, h] <;> omega

theorem length_drop_lt {x : String} {ts : Terms} (hx : x ∈ vars ts) :
    (drop x ts).length < ts.length := by
  induction ts with
  | nil => simp at hx
  | cons p ts ih =>
    obtain ⟨c, z⟩ := p
    by_cases h : z = x
    · have := length_drop_le x ts
      simp [drop, h]; omega
    · simp only [vars_cons, List.mem_cons] at hx
      have := ih (hx.resolve_left (Ne.symm h))
      simp [drop, h]; omega

theorem evalTerms_addTerm (σ : String → Rat) (c : Rat) (x : String) (ts : Terms) :
    evalTerms σ (addTerm c x ts) = c * σ x + evalTerms σ ts := by
  induction ts with
  | nil => by_cases hc : c = 0 <;> simp [addTerm, evalTerms, hc]
  | cons p ts ih =>
    obtain ⟨d, y⟩ := p
    by_cases h : y = x
    · subst h
      by_cases hd : d + c = 0
      · have : d = -c := by grind
        subst this; simp [addTerm, evalTerms]; grind
      · simp [addTerm, evalTerms, hd]; grind
    · simp [addTerm, evalTerms, h, ih]; grind

theorem mem_vars_addTerm {c : Rat} {x y : String} {ts : Terms} (h : y ∈ vars (addTerm c x ts)) :
    y = x ∨ y ∈ vars ts := by
  induction ts with
  | nil => by_cases hc : c = 0 <;> simp_all [addTerm]
  | cons p ts ih =>
    obtain ⟨d, z⟩ := p
    by_cases hz : z = x
    · subst hz
      by_cases hd : d + c = 0 <;> simp_all [addTerm]
    · simp only [addTerm, hz, ite_false, vars_cons, List.mem_cons] at h
      rcases h with h | h
      · simp [h]
      · rcases ih h with h | h <;> simp [h]

theorem evalTerms_normInto (σ : String → Rat) (acc ts : Terms) :
    evalTerms σ (normInto acc ts) = evalTerms σ acc + evalTerms σ ts := by
  induction ts generalizing acc with
  | nil => simp [normInto, evalTerms]
  | cons p ts ih =>
    obtain ⟨c, x⟩ := p
    simp only [normInto, ih, evalTerms_addTerm, evalTerms]
    grind

theorem evalTerms_norm (σ : String → Rat) (ts : Terms) :
    evalTerms σ (norm ts) = evalTerms σ ts := by
  simp [norm, evalTerms_normInto, evalTerms]

theorem mem_vars_normInto {y : String} {acc ts : Terms} (h : y ∈ vars (normInto acc ts)) :
    y ∈ vars acc ∨ y ∈ vars ts := by
  induction ts generalizing acc with
  | nil => exact Or.inl h
  | cons p ts ih =>
    obtain ⟨c, x⟩ := p
    rcases ih h with h | h
    · rcases mem_vars_addTerm h with h | h <;> simp [h]
    · simp [h]

theorem mem_vars_norm {y : String} {ts : Terms} (h : y ∈ vars (norm ts)) : y ∈ vars ts := by
  simpa using mem_vars_normInto h

/-! ## Substitution -/

/-- Substitute the expression `r` for the unknown `x` in `e`. -/
def Lin.subst (e : Lin) (x : String) (r : Lin) : Lin :=
  if x ∈ vars e.terms then
    let c := coeff x e.terms
    ⟨norm (drop x e.terms ++ scale c r.terms), e.const + c * r.const⟩
  else e

theorem Lin.eval_subst {σ : String → Rat} {x : String} {r : Lin} (h : σ x = r.eval σ)
    (e : Lin) : (e.subst x r).eval σ = e.eval σ := by
  unfold Lin.subst
  split
  · have := evalTerms_split σ x e.terms
    simp only [Lin.eval, evalTerms_norm, evalTerms_append, evalTerms_scale] at h ⊢
    grind
  · rfl

theorem Lin.mem_vars_subst {x y : String} {r e : Lin} (h : y ∈ vars (e.subst x r).terms) :
    (y ∈ vars e.terms ∧ y ≠ x) ∨ y ∈ vars r.terms := by
  unfold Lin.subst at h
  split at h
  · have := mem_vars_norm h
    simp only [vars_append, List.mem_append, vars_scale, mem_vars_drop] at this
    exact this
  · next hx => exact Or.inl ⟨h, fun hy => hx (hy ▸ h)⟩

/-! ## Solved forms -/

/-- A list of bindings `x ↦ r`, read as the equations `x = r`. -/
abbrev Sol := List (String × Lin)

def lookup (x : String) : Sol → Option Lin
  | [] => none
  | (y, r) :: sol => if y = x then some r else lookup x sol

def Sat (σ : String → Rat) (sol : Sol) : Prop := ∀ p ∈ sol, σ p.1 = p.2.eval σ

/-- `sol` is in solved form: no unknown is bound twice, and bindings only mention unbound
unknowns. -/
structure Inv (sol : Sol) : Prop where
  nodup : (sol.map Prod.fst).Nodup
  vals : ∀ p ∈ sol, ∀ y ∈ vars p.2.terms, lookup y sol = none

theorem lookup_mem {x : String} {r : Lin} {sol : Sol} (h : lookup x sol = some r) :
    (x, r) ∈ sol := by
  induction sol with
  | nil => simp [lookup] at h
  | cons p sol ih =>
    obtain ⟨y, s⟩ := p
    by_cases hy : y = x
    · subst hy; simp_all [lookup]
    · simp only [lookup, hy, ite_false] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_eq_none {x : String} {sol : Sol} :
    lookup x sol = none ↔ x ∉ sol.map Prod.fst := by
  induction sol with
  | nil => simp [lookup]
  | cons p sol ih =>
    obtain ⟨y, s⟩ := p
    by_cases hy : y = x
    · subst hy; simp [lookup]
    · simp [lookup, hy, ih]; grind

theorem lookup_of_mem {x : String} {r : Lin} {sol : Sol} (hnd : (sol.map Prod.fst).Nodup)
    (h : (x, r) ∈ sol) : lookup x sol = some r := by
  induction sol with
  | nil => simp at h
  | cons p sol ih =>
    obtain ⟨y, s⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [lookup]
    · have hy : y ≠ x := fun hy => hnd.1 (hy ▸ List.mem_map_of_mem (f := Prod.fst) h)
      simp [lookup, hy, ih hnd.2 h]

theorem lookup_map (f : Lin → Lin) (x : String) (sol : Sol) :
    lookup x (sol.map fun p => (p.1, f p.2)) = (lookup x sol).map f := by
  induction sol with
  | nil => rfl
  | cons p sol ih =>
    obtain ⟨y, s⟩ := p
    by_cases hy : y = x <;> simp [lookup, hy, ih]

/-- Replace every bound unknown of a formal sum by its binding. -/
def resolveTerms (sol : Sol) : Terms → Lin
  | [] => ⟨[], 0⟩
  | (c, x) :: ts =>
    let rest := resolveTerms sol ts
    match lookup x sol with
    | some r => ⟨scale c r.terms ++ rest.terms, c * r.const + rest.const⟩
    | none => ⟨(c, x) :: rest.terms, rest.const⟩

def Lin.resolve (sol : Sol) (e : Lin) : Lin :=
  let r := resolveTerms sol e.terms
  ⟨norm r.terms, r.const + e.const⟩

theorem eval_resolveTerms {σ : String → Rat} {sol : Sol} (hσ : Sat σ sol) (ts : Terms) :
    (resolveTerms sol ts).eval σ = evalTerms σ ts := by
  induction ts with
  | nil => simp [resolveTerms, Lin.eval, evalTerms]
  | cons p ts ih =>
    obtain ⟨c, x⟩ := p
    simp only [Lin.eval] at ih
    simp only [resolveTerms]
    split
    · next r hr =>
      have hx := hσ _ (lookup_mem hr)
      simp only [Lin.eval] at hx ⊢
      simp only [evalTerms_append, evalTerms_scale, evalTerms]
      grind
    · simp only [Lin.eval, evalTerms] at ih ⊢; grind

theorem Lin.eval_resolve {σ : String → Rat} {sol : Sol} (hσ : Sat σ sol) (e : Lin) :
    (e.resolve sol).eval σ = e.eval σ := by
  have := eval_resolveTerms hσ e.terms
  simp only [Lin.resolve, Lin.eval, evalTerms_norm] at this ⊢
  grind

theorem mem_vars_resolveTerms {sol : Sol} {y : String} {ts : Terms}
    (h : y ∈ vars (resolveTerms sol ts).terms) :
    (y ∈ vars ts ∧ lookup y sol = none) ∨
      ∃ x r, lookup x sol = some r ∧ y ∈ vars r.terms := by
  induction ts with
  | nil => simp [resolveTerms] at h
  | cons p ts ih =>
    obtain ⟨c, x⟩ := p
    simp only [resolveTerms] at h
    split at h
    · next r hr =>
      simp only [vars_append, List.mem_append, vars_scale] at h
      rcases h with h | h
      · exact Or.inr ⟨x, r, hr, h⟩
      · rcases ih h with ⟨h1, h2⟩ | h
        · exact Or.inl ⟨by simp [h1], h2⟩
        · exact Or.inr h
    · next hr =>
      simp only [vars_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl ⟨by simp, hr⟩
      · rcases ih h with ⟨h1, h2⟩ | h
        · exact Or.inl ⟨by simp [h1], h2⟩
        · exact Or.inr h

/-- In solved form, a resolved equation only mentions unbound unknowns. -/
theorem lookup_eq_none_of_resolve {sol : Sol} (hi : Inv sol) {e : Lin} {x : String}
    (hx : x ∈ vars (e.resolve sol).terms) : lookup x sol = none := by
  rcases mem_vars_resolveTerms (mem_vars_norm hx) with ⟨-, hl⟩ | ⟨y, r, hl, hx⟩
  · exact hl
  · exact hi.vals _ (lookup_mem hl) x hx

/-- Record the binding `x = r`, eliminating `x` from all existing bindings. -/
def extend (sol : Sol) (x : String) (r : Lin) : Sol :=
  (x, r) :: sol.map fun p => (p.1, p.2.subst x r)

theorem sat_extend {σ : String → Rat} {sol : Sol} {x : String} {r : Lin} :
    Sat σ (extend sol x r) ↔ σ x = r.eval σ ∧ Sat σ sol := by
  constructor
  · intro h
    have hx : σ x = r.eval σ := h (x, r) (by simp [extend])
    refine ⟨hx, fun p hp => ?_⟩
    have hmem : (p.1, p.2.subst x r) ∈ extend sol x r :=
      List.mem_cons_of_mem _
        (List.mem_map_of_mem (f := fun p : String × Lin => (p.1, p.2.subst x r)) hp)
    have := h _ hmem
    rwa [Lin.eval_subst hx] at this
  · rintro ⟨hx, h⟩ p hp
    simp only [extend, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact hx
    · simp only [Lin.eval_subst hx]; exact h q hq

theorem lookup_extend {sol : Sol} {x y : String} {r : Lin} :
    lookup y (extend sol x r) = if x = y then some r else (lookup y sol).map (·.subst x r) := by
  simp only [extend, lookup]
  split
  · rfl
  · exact lookup_map (·.subst x r) y sol

theorem lookup_extend_eq_none {sol : Sol} {x y : String} {r : Lin} :
    lookup y (extend sol x r) = none ↔ y ≠ x ∧ lookup y sol = none := by
  simp only [lookup_extend]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

theorem inv_extend {sol : Sol} {x : String} {r : Lin} (hi : Inv sol) (hx : lookup x sol = none)
    (hr : ∀ y ∈ vars r.terms, y ≠ x ∧ lookup y sol = none) : Inv (extend sol x r) := by
  refine ⟨?_, ?_⟩
  · simp only [extend, List.map_cons, List.map_map, List.nodup_cons]
    have : (Prod.fst ∘ fun p : String × Lin => (p.1, p.2.subst x r)) = Prod.fst := rfl
    rw [this]
    exact ⟨lookup_eq_none.1 hx, hi.nodup⟩
  · intro p hp y hy
    rw [lookup_extend_eq_none]
    simp only [extend, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact hr y hy
    · rcases Lin.mem_vars_subst hy with ⟨hy, hne⟩ | hy
      · exact ⟨hne, hi.vals q hq y hy⟩
      · exact hr y hy

/-! ## Solving a single equation -/

/-- Solve the single equation `ts + k = 0`, all of whose unknowns are unbound, and record the
solution in `sol`. Returns `none` iff the equation has no solution (all its coefficients are `0`,
but `k` is not). -/
def solveEq (sol : Sol) (ts : Terms) (k : Rat) : Option Sol :=
  match _hv : vars ts with
  | [] => if k = 0 then some sol else none
  | x :: _ =>
    let c := coeff x ts
    if c = 0 then solveEq sol (drop x ts) k
    -- `c·x + rest + k = 0`, hence `x = -(rest + k) / c`.
    else some (extend sol x ⟨scale (-1 / c) (drop x ts), -k / c⟩)
termination_by ts.length
decreasing_by exact length_drop_lt (by rw [_hv]; exact List.mem_cons_self)

theorem eq_nil_of_vars_eq_nil {ts : Terms} (h : vars ts = []) : ts = [] :=
  List.map_eq_nil_iff.1 h

/-- Every solution of the new bindings solves the old ones and the equation. -/
theorem solveEq_sound {sol sol' : Sol} {ts : Terms} {k : Rat} (h : solveEq sol ts k = some sol')
    {τ : String → Rat} (hτ : Sat τ sol') : Sat τ sol ∧ evalTerms τ ts + k = 0 := by
  fun_induction solveEq sol ts k generalizing sol' with
  | case1 ts hv hk =>
    simp only [Option.some.injEq] at h
    subst h
    simp [eq_nil_of_vars_eq_nil hv, evalTerms, hk, hτ]
  | case3 ts x tail hv c hc ih =>
    obtain ⟨hsol, he⟩ := ih h hτ
    simp only [c] at hc
    refine ⟨hsol, ?_⟩
    rw [evalTerms_split τ x ts, hc]
    grind
  | case4 ts x tail hv c hc =>
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hx, hsol⟩ := sat_extend.1 hτ
    refine ⟨hsol, ?_⟩
    simp only [c] at hc hx
    simp only [Lin.eval, evalTerms_scale] at hx
    rw [evalTerms_split τ x ts, hx]
    grind
  | _ => simp at h

/-- Solving an equation in unbound unknowns preserves the solved form. -/
theorem solveEq_inv {sol sol' : Sol} {ts : Terms} {k : Rat} (h : solveEq sol ts k = some sol')
    (hi : Inv sol) (hg : ∀ x ∈ vars ts, lookup x sol = none) : Inv sol' := by
  fun_induction solveEq sol ts k generalizing sol' with
  | case1 =>
    simp only [Option.some.injEq] at h
    subst h
    exact hi
  | case3 ts x tail hv c hc ih =>
    exact ih h fun z hz => hg z (mem_vars_drop.1 hz).1
  | case4 ts x tail hv c hc =>
    simp only [Option.some.injEq] at h
    subst h
    refine inv_extend hi (hg x (by rw [hv]; exact List.mem_cons_self)) fun y hy => ?_
    rw [vars_scale, mem_vars_drop] at hy
    exact ⟨hy.2, hg y hy.1⟩
  | _ => simp at h

/-- If `σ` solves the bindings and the equation, then `solveEq` succeeds, and `σ` still solves
the new bindings. -/
theorem solveEq_complete {sol : Sol} {ts : Terms} {k : Rat} {σ : String → Rat}
    (hσ : Sat σ sol) (he : evalTerms σ ts + k = 0) :
    ∃ sol', solveEq sol ts k = some sol' ∧ Sat σ sol' := by
  fun_induction solveEq sol ts k with
  | case1 => exact ⟨_, rfl, hσ⟩
  | case2 ts hv hk =>
    simp [eq_nil_of_vars_eq_nil hv, evalTerms] at he
    exact absurd he hk
  | case3 ts x tail hv c hc ih =>
    simp only [c] at hc
    refine ih ?_
    rw [evalTerms_split σ x ts, hc] at he
    grind
  | case4 ts x tail hv c hc =>
    refine ⟨_, rfl, sat_extend.2 ⟨?_, hσ⟩⟩
    simp only [c] at hc ⊢
    simp only [Lin.eval, evalTerms_scale]
    rw [evalTerms_split σ x ts] at he
    grind

/-! ## Solving a system -/

/-- Process the equations one at a time. An equation that contradicts the previous ones is
skipped. -/
def solveAll (sol : Sol) : List Lin → Sol
  | [] => sol
  | e :: es =>
    let e' := e.resolve sol
    match solveEq sol e'.terms e'.const with
    | some sol' => solveAll sol' es
    | none => solveAll sol es

/-- The solution obtained by setting every free unknown to `0`. -/
def canon (sol : Sol) (x : String) : Rat :=
  match lookup x sol with
  | some r => r.const
  | none => 0

/-- Solve the system `es` (each `e ∈ es` standing for `e = 0`); read off values with `canon`. -/
def solve (es : List Lin) : Sol := solveAll [] es

theorem sat_canon {sol : Sol} (hi : Inv sol) : Sat (canon sol) sol := by
  intro p hp
  have h1 : lookup p.1 sol = some p.2 := lookup_of_mem hi.nodup hp
  have h2 : evalTerms (canon sol) p.2.terms = 0 :=
    evalTerms_eq_zero fun y hy => by simp [canon, hi.vals p hp y hy]
  simp [canon, h1, Lin.eval, h2]

theorem solveAll_spec {sol : Sol} {es : List Lin} (hi : Inv sol) {σ : String → Rat}
    (hσ : Sat σ sol) (hes : ∀ e ∈ es, e.eval σ = 0) :
    Inv (solveAll sol es) ∧
      ∀ τ, Sat τ (solveAll sol es) → Sat τ sol ∧ ∀ e ∈ es, e.eval τ = 0 := by
  induction es generalizing sol with
  | nil => exact ⟨hi, fun τ hτ => ⟨hτ, by simp⟩⟩
  | cons e es ih =>
    have he : evalTerms σ (e.resolve sol).terms + (e.resolve sol).const = 0 := by
      have := Lin.eval_resolve hσ e
      simp only [Lin.eval] at this
      rw [this]
      exact hes e List.mem_cons_self
    obtain ⟨sol', hsol', hσ'⟩ := solveEq_complete hσ he
    have hi' := solveEq_inv hsol' hi fun x hx => lookup_eq_none_of_resolve hi hx
    obtain ⟨hinv, hsound⟩ := ih hi' hσ' fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    simp only [solveAll, hsol']
    refine ⟨hinv, fun τ hτ => ?_⟩
    obtain ⟨hτ', hτes⟩ := hsound τ hτ
    obtain ⟨hτsol, hτe⟩ := solveEq_sound hsol' hτ'
    refine ⟨hτsol, fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · rw [← Lin.eval_resolve hτsol]
      exact hτe
    · exact hτes e' he'

/-- **Correctness of `solve`.** If the equations have a common solution, then `canon (solve es)`
is one. -/
theorem solve_spec (es : List Lin) (hs : ∃ σ, ∀ e ∈ es, e.eval σ = 0) :
    ∀ e ∈ es, e.eval (canon (solve es)) = 0 := by
  obtain ⟨σ, hσ⟩ := hs
  have hi : Inv [] := ⟨by simp, by simp⟩
  obtain ⟨hi', hsound⟩ := solveAll_spec hi (σ := σ) (by simp [Sat]) hσ
  exact (hsound _ (sat_canon hi')).2

end LinearSolver

end
