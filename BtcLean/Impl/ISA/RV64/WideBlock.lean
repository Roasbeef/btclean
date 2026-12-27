import BtcLean.Impl.ISA.RV64.WideMachine
import BtcLean.Impl.ISA.RV64.Served

/-!
  # Straight stretches of the wide RV64 machine

  The decoder first tries the instructions of the first machine and then the
  added ones. A block ends at a control transfer, at a store or at a chosen
  offset. Its obligations are the memory permissions of the instructions and
  the rest of the run behind the last one.

  Checked claims:
  * A decoded block whose obligations hold leads to the conclusion of the run.
  * A run of the first machine with library calls is one of the wide machine.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State Instruction Text.Mapped)

/-- An instruction of the wide machine. -/
inductive Op where
  /-- An instruction of the first machine. -/
  | base (op : Instruction)
  /-- One of the added instructions. -/
  | more (op : Extra)
  deriving Lean.ToExpr

/-- The effect of an instruction of `width` bytes. -/
def Op.execute (width : Nat) (s : State) : Op → State
  | .base op => Btcd.RiscV.execute op width s
  | .more op => Wide.execute op width s

/-- The memory permissions of an instruction. -/
def Op.Allowed (p : Permissions) (regs : Nat → Word) : Op → Prop
  | .base op => RV64.Allowed p regs op
  | .more op => Wide.Allowed p regs op

/-- Decode an added instruction at an offset of a symbol. -/
def extraAt (code : Array (BitVec 8)) (off : Nat) : Option (Extra × Nat) :=
  if off + 2 ≤ code.size then
    let first := imageWord code off 2
    if first % 4 = 3 then
      if off + 4 ≤ code.size then (decode32 (imageWord code off 4)).map (·, 4) else none
    else (decode16 first).map (·, 2)
  else none

/-- Decode an instruction of the wide machine at an offset of a symbol. -/
def decodeAt (code : Array (BitVec 8)) (off : Nat) : Option (Op × Nat) :=
  match RV64.decodeAt code off with
  | some (op, n) => some (.base op, n)
  | none => (extraAt code off).map fun (op, n) => (.more op, n)

/-- The next instruction is the one behind this one, and memory is unchanged. -/
def Op.straight : Op → Bool
  | .base op =>
    match op with
    | .sb .. | .sh .. | .sw .. | .sd .. | .beq .. | .bne .. | .bltu .. | .blt .. | .bge ..
    | .bgeu .. | .jal .. | .jalr .. => false
    | _ => true
  | .more op =>
    match op with
    | .amoaddw .. | .fsd .. => false
    | _ => true

/-- A stretch of code with an explicit last instruction. -/
inductive Stretch where
  /-- An instruction followed by the rest of the stretch. -/
  | next (op : Op) (width : Nat) (tail : Stretch)
  /-- The last instruction. -/
  | last (op : Op) (width : Nat)
  deriving Lean.ToExpr

/-- Read the stretch at an offset. It also ends in front of the offsets
`joins`. The fuel bounds the number of instructions. -/
def stretch (code : Array (BitVec 8)) (joins : List Nat) (off : Nat) : Nat → Option Stretch
  | 0 => none
  | fuel + 1 =>
    match decodeAt code off with
    | none => none
    | some (op, n) =>
      if op.straight && !joins.contains (off + n) then
        (stretch code joins (off + n) fuel).map (.next op n)
      else some (.last op n)

/-- What remains to be shown at the start of a stretch. -/
def Stretch.owes (p : Permissions) (rest : State → Prop) (s : State) : Stretch → Prop
  | .next op n tail => op.Allowed p s.regs ∧ tail.owes p rest (op.execute n s)
  | .last op n => op.Allowed p s.regs ∧ rest (op.execute n s)

/-- The code from `s` on, with the replies of the library, leads to `post`. -/
def Leads (p : Permissions) (lib : Library) (s : State) (post : State → Prop) : Prop :=
  ISA.Served (Step p) lib post s

variable {p : Permissions} {lib : Library} {post out : State → Prop} {s t : State}

/-- The run may stop. -/
theorem Leads.done (h : post s) : Leads p lib s post := Served.done h

/-- One step leads to the rest of the run. -/
theorem Leads.step (h : Step p s t) (k : Leads p lib t post) : Leads p lib s post :=
  Served.code (.single h) k

/-- Consecutive runs compose. -/
theorem Leads.bind (h : Leads p lib s post) (k : ∀ t, post t → Leads p lib t out) :
    Leads p lib s out := Served.bind h k

/-- A run establishes every consequence of its conclusion. -/
theorem Leads.mono (h : Leads p lib s post) (k : ∀ t, post t → out t) : Leads p lib s out :=
  Served.mono h k

/-- A library call continues from every reply. -/
theorem Leads.call (ready : lib.ready s) (some : ∃ t, lib.reply s t)
    (k : ∀ t, lib.reply s t → Leads p lib t post) : Leads p lib s post :=
  Served.call ready some k

/-- A run of the first machine is a run of the wide machine. -/
theorem Leads.of (h : RV64.Served p lib post s) : Leads p lib s post :=
  h (fun s => Leads p lib s post) (fun _ => .done)
    (fun _ _ path => Served.code (Trace.of path)) fun _ => .call

private theorem straight_effect {op : Op} (h : op.straight = true) (n : Nat) :
    (op.execute n s).pc = s.pc + BitVec.ofNat 64 n ∧ (op.execute n s).mem = s.mem := by
  cases op with
  | base op => cases op <;> first | exact ⟨rfl, rfl⟩ | contradiction
  | more op => cases op <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem extraAt_bounds {code : Array (BitVec 8)} {off n : Nat} {op : Extra}
    (dec : extraAt code off = some (op, n)) : (n = 2 ∨ n = 4) ∧ off + n ≤ code.size := by
  unfold extraAt at dec
  split at dec
  · dsimp only at dec
    split at dec
    · split at dec
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec
        obtain ⟨_, _, _, rfl⟩ := dec
        exact ⟨.inr rfl, by assumption⟩
      · contradiction
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec
      obtain ⟨_, _, _, rfl⟩ := dec
      exact ⟨.inl rfl, by assumption⟩
  · contradiction

/-- A decoded instruction has two or four bytes, all inside the symbol. -/
theorem decodeAt_bounds {code : Array (BitVec 8)} {off n : Nat} {op : Op}
    (dec : decodeAt code off = some (op, n)) : (n = 2 ∨ n = 4) ∧ off + n ≤ code.size := by
  unfold decodeAt at dec
  split at dec
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at dec
    obtain ⟨_, rfl⟩ := dec
    exact RV64.decodeAt_bounds h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec
    obtain ⟨⟨_, _⟩, h, _, rfl⟩ := dec
    exact extraAt_bounds h

variable {base : Word} {code : Array (BitVec 8)} {m : Memory} {r : Nat → Word}

private theorem fetch_of_extraAt {off n : Nat} {op : Extra} (mapped : Text.Mapped base code m)
    (fits : code.size ≤ 2 ^ 64) (decoded : extraAt code off = some (op, n)) :
    fetch ⟨base + BitVec.ofNat 64 off, r, m⟩ = some (op, n) := by
  unfold extraAt at decoded
  split at decoded
  · rename_i bound
    simp only [fetch, read_image mapped fits off 2 bound]
    unfold imageWord at decoded
    dsimp only at decoded
    split at decoded
    · rename_i wide
      split at decoded
      · rename_i bound4
        rw [ite_eq_left wide, read_image mapped fits off 4 bound4]
        exact decoded
      · contradiction
    · rename_i narrow
      rw [ite_eq_right narrow]
      exact decoded
  · contradiction

private theorem step_of_decodeAt {off n : Nat} {op : Op} (mapped : Text.Mapped base code m)
    (ex : TextAccess p base code.size) (even : off % 2 = 0)
    (dec : decodeAt code off = some (op, n)) (allowed : op.Allowed p r) :
    Step p ⟨base + BitVec.ofNat 64 off, r, m⟩
      (op.execute n ⟨base + BitVec.ofNat 64 off, r, m⟩) := by
  have align : (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := ex.1
    omega
  unfold decodeAt at dec
  split at dec
  · rename_i h
    simp only [Option.some.injEq, Prod.mk.injEq] at dec
    obtain ⟨rfl, rfl⟩ := dec
    exact .inl (checked_of_decodeAt mapped ex.2 align h allowed)
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec
    obtain ⟨⟨op, n⟩, h, rfl, rfl⟩ := dec
    exact .inr ⟨align, op, n, fetch_of_extraAt mapped (by have := ex.2.1; omega) h,
      ex.2.field off n (extraAt_bounds h).2, allowed, rfl⟩

/-- A stretch whose obligations hold leads to the conclusion. -/
theorem leads_stretch (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat)
    (b : Stretch) (decoded : stretch code joins off fuel = some b) (even : off % 2 = 0)
    (ex : TextAccess p base code.size)
    (ok : b.owes p (fun s => Leads p lib s post) ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    Leads p lib ⟨base + BitVec.ofNat 64 off, r, m⟩ post := by
  induction fuel generalizing off b r with
  | zero => contradiction
  | succ k ih =>
    rw [stretch] at decoded
    cases h : decodeAt code off with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, n⟩ := pair
      simp only [h] at decoded
      split at decoded
      · rename_i cont
        obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp decoded
        rw [Stretch.owes] at ok
        refine .step (step_of_decodeAt mapped ex even h ok.1) ?_
        obtain ⟨pc, mem⟩ := straight_effect (s := ⟨base + BitVec.ofNat 64 off, r, m⟩)
          ((Bool.and_eq_true _ _).mp cont).1 n
        have next : (off + n) % 2 = 0 := by
          have := (decodeAt_bounds h).1
          omega
        cases he : op.execute n ⟨base + BitVec.ofNat 64 off, r, m⟩ with
        | mk addr regs mem' =>
          rw [he] at pc mem ok
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at pc
          change mem' = m at mem
          change addr = _ at pc
          subst addr mem'
          exact ih _ _ rest next ok.2
      · cases Option.some.inj decoded
        rw [Stretch.owes] at ok
        exact .step (step_of_decodeAt mapped ex even h ok.1) ok.2

end BtcLean.Impl.ISA.RV64.Wide
