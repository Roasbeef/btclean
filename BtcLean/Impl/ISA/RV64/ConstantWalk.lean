import BtcLean.Impl.ISA.BlockTactic
import BtcLean.Impl.ISA.RV64.Block
import BtcLean.Impl.ISA.Region

/-!
  # RV64 code that only compares constants

  The compiler turns a large switch into a tree of comparisons with constants.
  A small evaluator follows such code for one value of the switch. The kernel
  runs the evaluator on every value, so no branch needs a proof of its own.

  The evaluator knows some registers. It stops at the first instruction that it
  does not support, or that reads an unknown register.

  Checked claims:
  * One pass over the bytes of an image checks a list of instructions.
  * Every walk of the evaluator is a checked run of the machine.
  * The run changes no memory and only the registers that the evaluator lists.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- Instructions with their offsets and widths, as a search tree. The kernel
finds the instruction at an offset in a few steps. -/
inductive Program where
  | none
  | node (left : Program) (off : Nat) (step : Instruction × Nat) (right : Program)
  deriving Lean.ToExpr

/-- The instruction at an offset. -/
def Program.find (off : Nat) : Program → Option (Instruction × Nat)
  | .none => .none
  | .node left here step right =>
    bif Nat.beq off here then some step
    else bif Nat.ble off here then left.find off else right.find off

/-- The instructions in their order, before those of another list. -/
def Program.entries : Program → List (Nat × Instruction × Nat) → List (Nat × Instruction × Nat)
  | .none, more => more
  | .node left off step right, more => left.entries ((off, step) :: right.entries more)

/-- The listed instructions are those of the code. -/
def Program.Valid (code : Array (BitVec 8)) (prog : Program) : Prop :=
  ∀ off op n, prog.find off = some (op, n) →
    off + 4 ≤ code.size ∧ decodeAt (region code off 4) 0 = some (op, n)

/-- Compare a sorted list of instructions with the bytes from an offset on. The
last three bytes hold no listed instruction. -/
def matches? : List (BitVec 8) → Nat → List (Nat × Instruction × Nat) → Bool
  | b :: c :: d :: e :: rest, off, (o, op, n) :: prog =>
    if o = off then
      decide (decodeAt #[b, c, d, e] 0 = some (op, n)) &&
        matches? (c :: d :: e :: rest) (off + 1) prog
    else matches? (c :: d :: e :: rest) (off + 1) ((o, op, n) :: prog)
  | _, _, prog => prog.isEmpty

/-- Compare the instructions with the bytes of an image. -/
def Program.check (code : Array (BitVec 8)) (prog : Program) : Bool :=
  matches? code.toList 0 (prog.entries [])

/-- What the evaluator knows about the registers. The first entry for a
register counts. -/
abbrev Known := List (Nat × Word)

/-- The value of a register, if it is known. -/
def Known.get (known : Known) (k : Nat) : Option Word :=
  if k = 0 then some 0 else known.lookup k

/-- The next offset and the known registers after one instruction. -/
def follow (known : Known) (off : Nat) : Instruction × Nat → Option (Nat × Known)
  | (.addi d a v, n) => do
    let x ← known.get a
    some (off + n, if d = 0 then known else (d, x + v) :: known)
  | (.andi d a v, n) => do
    let x ← known.get a
    some (off + n, if d = 0 then known else (d, x &&& v) :: known)
  | (.add d a b, n) => do
    let x ← known.get a
    let y ← known.get b
    some (off + n, if d = 0 then known else (d, x + y) :: known)
  | (.beq a b v, n) => do
    let x ← known.get a
    let y ← known.get b
    some (if x == y then (BitVec.ofNat 64 off + v).toNat else off + n, known)
  | (.bne a b v, n) => do
    let x ← known.get a
    let y ← known.get b
    some (if x != y then (BitVec.ofNat 64 off + v).toNat else off + n, known)
  | (.bltu a b v, n) => do
    let x ← known.get a
    let y ← known.get b
    some (if decide (x.toNat < y.toNat) then (BitVec.ofNat 64 off + v).toNat else off + n, known)
  | (.bgeu a b v, n) => do
    let x ← known.get a
    let y ← known.get b
    some (if decide (y.toNat ≤ x.toNat) then (BitVec.ofNat 64 off + v).toNat else off + n, known)
  | (.jal 0 v, _) => some ((BitVec.ofNat 64 off + v).toNat, known)
  | _ => none

/-- Follow the code for at most this many instructions. -/
def walk (prog : Program) : Nat → Nat → Known → Nat × Known
  | 0, off, known => (off, known)
  | fuel + 1, off, known =>
    match prog.find off with
    | none => (off, known)
    | some step =>
      match follow known off step with
      | none => (off, known)
      | some (next, more) => if next % 2 = 0 then walk prog fuel next more else (off, known)

/-- The registers have the known values, and the others are as before. -/
def Agree (known : Known) (r t : Nat → Word) : Prop :=
  (∀ k v, known.lookup k = some v → t k = v) ∧ ∀ k, known.lookup k = none → t k = r k

variable {code : Array (BitVec 8)} {prog : Program} {base : Word} {m : Memory} {p : Permissions}
  {known : Known} {r t : Nat → Word} {off n next d : Nat} {op : Instruction} {more : Known}
  {v : Word}

private theorem matches_entry : ∀ (bytes : List (BitVec 8)) (off : Nat)
    (list : List (Nat × Instruction × Nat)),
    code.toList.drop off = bytes → matches? bytes off list = true → ∀ e ∈ list,
      e.1 + 4 ≤ code.size ∧ decodeAt (region code e.1 4) 0 = some e.2 := by
  intro bytes off list
  fun_induction matches? bytes off list with
  | case1 b c d e rest off op n prog ih =>
    intro eq ok x mem
    obtain ⟨here, more⟩ := (Bool.and_eq_true _ _).mp ok
    have next : code.toList.drop (off + 1) = c :: d :: e :: rest := by
      rw [← List.drop_drop, eq]
      rfl
    rcases List.mem_cons.mp mem with rfl | mem
    · have size := congrArg List.length eq
      simp only [List.length_drop, Array.length_toList, List.length_cons] at size
      refine ⟨by dsimp only; omega, ?_⟩
      rw [region, eq]
      exact of_decide_eq_true here
    · exact ih next more x mem
  | case2 b c d e rest off o op n prog other ih =>
    intro eq ok x mem
    refine ih ?_ ok x mem
    rw [← List.drop_drop, eq]
    rfl
  | case3 bytes off prog no =>
    intro _ ok x mem
    rw [List.isEmpty_iff.mp ok] at mem
    cases mem

private theorem entries_more {e : Nat × Instruction × Nat} :
    ∀ (prog : Program) (more : List (Nat × Instruction × Nat)), e ∈ more → e ∈ prog.entries more
  | .none, _, mem => mem
  | .node left _ _ right, more, mem =>
    entries_more left _ (.tail _ (entries_more right more mem))

private theorem find_entries {step : Instruction × Nat} : ∀ (prog : Program)
    (more : List (Nat × Instruction × Nat)), prog.find off = some step →
      (off, step) ∈ prog.entries more
  | .none, _, look => by cases look
  | .node left here got right, more, look => by
    rw [Program.find] at look
    cases same : Nat.beq off here with
    | true =>
      rw [same] at look
      obtain rfl := Nat.eq_of_beq_eq_true same
      obtain rfl := Option.some.inj look
      exact entries_more left _ (.head _)
    | false =>
      rw [same] at look
      cases low : Nat.ble off here with
      | true =>
        rw [low] at look
        exact find_entries left _ look
      | false =>
        rw [low] at look
        exact entries_more left _ (.tail _ (find_entries right more look))

/-- The check of the instructions against an image is sound. -/
theorem Program.check_valid (ok : prog.check code = true) : prog.Valid code := fun off op n look =>
  matches_entry _ 0 _ (by rw [List.drop_zero]) ok (off, op, n) (find_entries prog [] look)

private theorem agree_get (h : Agree known r t) {k : Nat} (get : known.get k = some v) :
    reg t k = v := by
  unfold Known.get at get
  unfold reg
  split at get
  · rw [ite_eq_left ‹_›]
    exact Option.some.inj get
  · rw [ite_eq_right ‹_›]
    exact h.1 k v get

private theorem agree_put (h : Agree known r t) (nz : d ≠ 0) :
    Agree ((d, v) :: known) r (put t d v) := by
  constructor
  · intro k u look
    rw [put_apply, ite_eq_right nz]
    by_cases same : k = d
    · rw [ite_eq_left same]
      subst same
      rw [List.lookup_cons_self] at look
      exact Option.some.inj look
    · rw [ite_eq_right same]
      rw [List.lookup_cons, show (k == d) = false from beq_eq_false_iff_ne.mpr same] at look
      exact h.1 k u look
  · intro k look
    rw [put_apply, ite_eq_right nz]
    by_cases same : k = d
    · subst same
      rw [List.lookup_cons_self] at look
      cases look
    · rw [ite_eq_right same]
      rw [List.lookup_cons, show (k == d) = false from beq_eq_false_iff_ne.mpr same] at look
      exact h.2 k look

private theorem at_next : base + BitVec.ofNat 64 off + BitVec.ofNat 64 n =
    base + BitVec.ofNat 64 (off + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem at_jump : base + BitVec.ofNat 64 off + v =
    base + BitVec.ofNat 64 (BitVec.ofNat 64 off + v).toNat := by
  rw [BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem at_branch (take : Bool) :
    (if take then base + BitVec.ofNat 64 off + v else
      base + BitVec.ofNat 64 off + BitVec.ofNat 64 n) =
      base + BitVec.ofNat 64 (if take then (BitVec.ofNat 64 off + v).toNat else off + n) := by
  cases take
  · exact at_next
  · exact at_jump

private theorem agree_set (h : Agree known r t) :
    Agree (if d = 0 then known else (d, v) :: known) r (put t d v) := by
  by_cases nz : d = 0
  · rw [ite_eq_left nz, nz]
    exact h
  · rw [ite_eq_right nz]
    exact agree_put h nz

/-- One step of the evaluator is one instruction of the machine. -/
private theorem follow_step (h : Agree known r t)
    (go : follow known off (op, n) = some (next, more)) :
    Allowed p t op ∧ ∃ u, execute op n ⟨base + BitVec.ofNat 64 off, t, m⟩ =
      ⟨base + BitVec.ofNat 64 next, u, m⟩ ∧ Agree more r u := by
  unfold follow at go
  split at go
  case h_1 | h_2 =>
    rename_i d a v n eq
    cases eq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at go
    obtain ⟨x, get, go⟩ := go
    cases Option.some.inj go
    refine ⟨trivial, _, ?_, agree_set h⟩
    simp only [execute, agree_get h get, at_next]
  case h_3 =>
    rename_i d a b n eq
    cases eq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at go
    obtain ⟨x, one, y, two, go⟩ := go
    cases Option.some.inj go
    refine ⟨trivial, _, ?_, agree_set h⟩
    simp only [execute, agree_get h one, agree_get h two, at_next]
  case h_4 | h_5 | h_6 | h_7 =>
    rename_i a b v n eq
    cases eq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at go
    obtain ⟨x, one, y, two, go⟩ := go
    cases Option.some.inj go
    refine ⟨trivial, t, ?_, h⟩
    simp only [execute, agree_get h one, agree_get h two, at_branch]
  case h_8 =>
    rename_i v n eq
    cases eq
    cases Option.some.inj go
    refine ⟨trivial, t, ?_, h⟩
    simp only [execute, put, ↓reduceIte, at_jump]
  · cases go

/-- The machine follows the walk of the evaluator. -/
theorem walk_run (valid : prog.Valid code) (mapped : Mapped base code m)
    (ex : TextAccess p base code.size) (fuel : Nat) (even : off % 2 = 0) (h : Agree known r t) :
    CheckedArrives p ⟨base + BitVec.ofNat 64 off, t, m⟩ (fun s =>
      s.pc = base + BitVec.ofNat 64 (walk prog fuel off known).1 ∧ s.mem = m ∧
        Agree (walk prog fuel off known).2 r s.regs) := by
  induction fuel generalizing off known t with
  | zero => exact ⟨_, .refl, rfl, rfl, h⟩
  | succ fuel ih =>
    unfold walk
    split
    · exact ⟨_, .refl, rfl, rfl, h⟩
    rename_i step look
    obtain ⟨op, n⟩ := step
    split
    · exact ⟨_, .refl, rfl, rfl, h⟩
    rename_i next more go
    split
    · rename_i even'
      obtain ⟨allowed, u, eq, h'⟩ := follow_step (p := p) (base := base) (m := m) h go
      have align : (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := ex.1
        omega
      obtain ⟨fits, dec⟩ := valid _ _ _ look
      have first := checked_of_decodeAt (r := t) (region_mapped mapped off 4)
        (region_span ex.2 fits) (by rwa [BitVec.add_zero]) dec allowed
      rw [BitVec.add_zero, eq] at first
      obtain ⟨s, path, done⟩ := ih even' h'
      exact ⟨s, path.head first, done⟩
    · exact ⟨_, .refl, rfl, rfl, h⟩

/-- A balanced search tree for a sorted list of instructions. -/
def Program.ofList : Nat → List (Nat × Instruction × Nat) → Program
  | 0, _ => .none
  | fuel + 1, list =>
    match list.drop (list.length / 2) with
    | [] => .none
    | (off, step) :: right =>
      .node (ofList fuel (list.take (list.length / 2))) off step (ofList fuel right)

open Lean Elab Term Meta in
/-- Decode the comparisons, constants and jumps in a range of an image. The
kernel checks the result against the image. -/
elab "isa_program " image:ident start:num stop:num : term => do
  let bytesType := toTypeExpr (Array (BitVec 8))
  let src ← elabTerm image (some bytesType)
  let bytes ← unsafe evalExpr (Array (BitVec 8)) bytesType src
  let mut off := start.getNat
  let mut prog : List (Nat × Instruction × Nat) := []
  while off < stop.getNat do
    match decodeAt bytes off with
    | none => off := off + 2
    | some (op, n) =>
      match op with
      | .addi .. | .andi .. | .add .. | .beq .. | .bne .. | .bltu .. | .bgeu .. | .jal 0 _ =>
        prog := (off, op, n) :: prog
      | _ => pure ()
      off := off + n
  return toExpr (Program.ofList prog.length prog.reverse)

end BtcLean.Impl.ISA.RV64
