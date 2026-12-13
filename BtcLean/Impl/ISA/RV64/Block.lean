import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.Need
import BtcLean.Impl.Btcd.RiscV.Execution

/-!
  # Checked execution of a straight-line RV64 block

  Decoding follows the actual instruction lengths. It stops at control transfers,
  stores and requested join points. A store requires a new mapping proof before
  the next fetch. For the original Go return contract we distinguish the exact
  four-byte RET encoding from other jumps. Core also uses the two-byte
  C.JR x1. The two proofs require their respective return encodings.

  Checked claims:
  * Discharging the continuation of a decoded block proves finite execution
    to a retired return on the memory-fetching machine.
  * With a permission map each fetched byte is executable, the PC is even
    and every data operand is aligned and permitted.
  * The same block can stop at a specified intermediate state along a finite trace.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- A nonempty sequence with an explicit last operation. A return discharges
the postcondition directly. Any other exit requires another finite trace. -/
inductive Block where
  | next (op : Instruction) (width : Nat) (tail : Block)
  | exit (op : Instruction) (width : Nat)
  | ret (op : Instruction) (width : Nat)
  deriving Lean.ToExpr

private def linear : Instruction → Bool
  | .sb .. | .sh .. | .sw .. | .sd .. | .beq .. | .bne .. | .bltu ..
  | .blt .. | .bge .. | .bgeu .. | .jal .. | .jalr .. => false
  | _ => true

private theorem fallthrough {op : Instruction} (h : linear op = true) (s : State) (n : Nat) :
    (execute op n s).pc = s.pc + BitVec.ofNat 64 n ∧ (execute op n s).mem = s.mem := by
  cases op <;> first | exact ⟨rfl, rfl⟩ | contradiction

/-- Read a nonempty block from the image. Fuel bounds decoding work only.
Running out of fuel without reaching a boundary rejects the block. -/
private def decodeEnding (size expected : Nat) (code : Array (BitVec 8)) (joins : List Nat)
    (off : Nat) : Nat → Option Block
  | 0 => none
  | fuel + 1 =>
    match decodeAt code off with
    | none => none
    | some (op, n) =>
      if linear op && !joins.contains (off + n) then
        (decodeEnding size expected code joins (off + n) fuel).map (.next op n)
      else if off + size ≤ code.size ∧ imageWord code off size = expected then
        some (.ret op n)
      else some (.exit op n)

/-- Decode a block with the four-byte JALR x0,x1,0 as its return. -/
def decodeBlock := decodeEnding 4 0x8067

/-- Decode a block with the compressed C.JR x1 as its return. -/
def compactBlock := decodeEnding 2 0x8082

/-- A finite execution that retires C.JR x1 and satisfies the specified
postcondition at the caller. -/
def FinishesC (s : State) (post : State → Prop) : Prop :=
  ∃ before after, Reaches s before ∧ readLE before.mem before.pc 2 = 0x8082 ∧
    step before = some after ∧ post after

/-- The remaining proof obligation after symbolic execution of a block. -/
def Block.pre (follow finish : State → Prop) (s : State) : Block → Prop
  | .next op n tail => tail.pre follow finish (execute op n s)
  | .exit op n => follow (execute op n s)
  | .ret op n => finish (execute op n s)

private theorem through_block (size : Nat) (expected : Word)
    {follow finish : State → Prop}
    (advanceStep : ∀ {s t}, step s = some t → follow t → follow s)
    (retire : ∀ {s t}, step s = some t → readLE s.mem s.pc size = expected → finish t → follow s)
    {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeEnding size expected.toNat code joins off fuel = some b)
    (fits : code.size ≤ 2 ^ 64)
    {r : Nat → Word}
    (ok : b.pre follow finish ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    follow ⟨base + BitVec.ofNat 64 off, r, m⟩ := by
  induction fuel generalizing off b r with
  | zero => contradiction
  | succ k ih =>
    rw [decodeEnding] at decoded
    cases h : decodeAt code off with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, n⟩ := pair
      have first := step_of_decodeAt mapped fits h r
      simp only [h] at decoded
      split at decoded
      · rename_i cont
        obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
        subst b
        apply advanceStep first
        simp only [Block.pre] at ok
        have lin := (Bool.and_eq_true _ _).mp cont |>.1
        obtain ⟨pc, mem⟩ := fallthrough lin (⟨base + BitVec.ofNat 64 off, r, m⟩ : State) n
        cases he : execute op n ⟨base + BitVec.ofNat 64 off, r, m⟩ with
        | mk p regs mem' =>
          rw [he] at pc mem ok
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at pc
          change mem' = m at mem
          change p = _ at pc
          subst p mem'
          exact ih _ _ rest ok
      · split at decoded
        · rename_i ret
          cases Option.some.inj decoded
          refine retire first ?_ ok
          apply BitVec.eq_of_toNat_eq
          rw [read_image mapped fits off size ret.1]
          exact ret.2
        · cases Option.some.inj decoded
          exact advanceStep first ok

/-- A successful image decode and its symbolic continuation give an execution
through the exact return instruction, with every fetch from machine memory. -/
theorem finishes_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {r : Nat → Word} {post : State → Prop}
    (ok : b.pre (fun s => Finishes s post) post ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    Finishes ⟨base + BitVec.ofNat 64 off, r, m⟩ post :=
  through_block 4 0x8067 (fun h tail => advance h tail) (fun h ret tail => retireReturn h ret tail)
    mapped joins off fuel b decoded fits ok

/-- A checked block for a compressed return ends only after fetching and
executing the two-byte return from memory. -/
theorem finishesC_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : compactBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {r : Nat → Word} {post : State → Prop}
    (ok : b.pre (fun s => FinishesC s post) post ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    FinishesC ⟨base + BitVec.ofNat 64 off, r, m⟩ post := by
  refine through_block 2 0x8082 ?_ ?_ mapped joins off fuel b decoded fits ok
  · rintro s t h ⟨before, after, path, rest⟩
    exact ⟨before, after, path.head h, rest⟩
  · exact fun {s t} h ret done => ⟨s, t, .refl, ret, h, done⟩

/-- An intermediate continuation gives a finite trace to the requested cut point. -/
theorem arrives_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {r : Nat → Word} {post : State → Prop}
    (ok : b.pre (fun s => Arrives s post) (fun s => Arrives s post)
       ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    Arrives ⟨base + BitVec.ofNat 64 off, r, m⟩ post :=
  through_block 4 0x8067 (fun h tail => Arrives.head h tail) (fun h _ tail => Arrives.head h tail)
    mapped joins off fuel b decoded fits ok

/-- Use the original return statement without a map and check
permissions throughout the path when a map is supplied. -/
def RunToRet (mode : Option Permissions) (s : State) (post : State → Prop) : Prop :=
  match mode with
  | none => Finishes s post
  | some p => Returns p s post

/-- Use the compact return statement for functions ending in C.JR x1. -/
def RunToRetC (mode : Option Permissions) (s : State) (post : State → Prop) : Prop :=
  match mode with
  | none => FinishesC s post
  | some p => Returns p s post

/-- The symbol starts on a halfword boundary and all its bytes are executable. -/
def TextAccess (p : Permissions) (base : Word) (size : Nat) : Prop :=
  base.toNat % 2 = 0 ∧ Span p.executable base size

/-- Each instruction requires its data accesses in its incoming register
state. The last instruction on the return path must decode to JALR x0,x1,0. -/
def Block.checkedPre (mode : Option Permissions) (follow finish : State → Prop)
    (s : State) : Block → Prop
  | .next op n tail => Need mode (fun p => Allowed p s.regs op) ∧
    tail.checkedPre mode follow finish (execute op n s)
  | .exit op n => Need mode (fun p => Allowed p s.regs op) ∧ follow (execute op n s)
  | .ret op n => op = .jalr 0 1 0 ∧ finish (execute op n s)

private theorem plain {s : State} {follow finish : State → Prop} {b : Block}
    (h : b.checkedPre none follow finish s) : b.pre follow finish s := by
  induction b generalizing s with
  | next _ _ _ ih => exact ih h.2
  | exit | ret => exact h.2

/-- A finite trace through permitted instructions reaches a continuation. -/
def CheckedArrives (p : Permissions) (s : State) (post : State → Prop) : Prop :=
  ∃ t, CheckedTrace p s t ∧ post t

private theorem checked (size expected : Nat)
    {p : Permissions} {work post : State → Prop}
    (prepend : ∀ {s t}, CheckedStep p s t → work t → work s)
    (retired : ∀ {s t}, (∃ n, fetch s = some (.jalr 0 1 0, n)) →
      CheckedStep p s t → post t → work s)
    {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeEnding size expected code joins off fuel = some b)
    {r : Nat → Word}
    (even : off % 2 = 0) (ex : TextAccess p base code.size)
    (ok : b.checkedPre (some p) work post
      ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    work ⟨base + BitVec.ofNat 64 off, r, m⟩ := by
  induction fuel generalizing off b r with
  | zero => contradiction
  | succ k ih =>
    rw [decodeEnding] at decoded
    cases h : decodeAt code off with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, n⟩ := pair
      have align : (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := ex.1
        omega
      have first := checked_of_decodeAt (r := r) mapped ex.2 align h
      simp only [h] at decoded
      split at decoded
      · rename_i cont
        obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
        subst b
        rw [Block.checkedPre] at ok
        apply prepend (first (ok.1 p rfl))
        have lin := (Bool.and_eq_true _ _).mp cont |>.1
        obtain ⟨pc, mem⟩ := fallthrough lin (⟨base + BitVec.ofNat 64 off, r, m⟩ : State) n
        have next : (off + n) % 2 = 0 := by
          have := (decodeAt_bounds h).1
          omega
        cases he : execute op n ⟨base + BitVec.ofNat 64 off, r, m⟩ with
        | mk addr regs mem' =>
          rw [he] at pc mem ok
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at pc
          change mem' = m at mem
          change addr = _ at pc
          subst addr mem'
          exact ih _ _ rest next ok.2
      · split at decoded
        · cases Option.some.inj decoded
          rw [Block.checkedPre] at ok
          obtain ⟨rfl, result⟩ := ok
          exact retired ⟨n, fetch_of_decodeAt mapped (by have := ex.2.1; omega) h r⟩
            (first trivial) result
        · cases Option.some.inj decoded
          rw [Block.checkedPre] at ok
          exact prepend (first (ok.1 p rfl)) ok.2

/-- A standard return block proves the functional result and, with a
permission map, checks the fetch alignment and all memory operands. -/
theorem returns_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {mode : Option Permissions} {r : Nat → Word} {post : State → Prop}
    (even : off % 2 = 0) (ex : Need mode (fun p => TextAccess p base code.size))
    (ok : b.checkedPre mode (fun s => RunToRet mode s post) post
      ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    RunToRet mode ⟨base + BitVec.ofNat 64 off, r, m⟩ post := by
  cases mode with
  | none => exact finishes_block mapped joins off fuel b decoded fits (plain ok)
  | some p =>
    exact checked 4 0x8067 (fun step => Returns.prepend (.single step))
      (fun {s t} ret step done => ⟨s, t, .refl, ret, step, done⟩)
      mapped joins off fuel b decoded even (ex p rfl) ok

/-- A compact return block proves the functional result and, with a
permission map, checks the fetch alignment and all memory operands. -/
theorem returnsC_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : compactBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {mode : Option Permissions} {r : Nat → Word} {post : State → Prop}
    (even : off % 2 = 0) (ex : Need mode (fun p => TextAccess p base code.size))
    (ok : b.checkedPre mode (fun s => RunToRetC mode s post) post
      ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    RunToRetC mode ⟨base + BitVec.ofNat 64 off, r, m⟩ post := by
  cases mode with
  | none => exact finishesC_block mapped joins off fuel b decoded fits (plain ok)
  | some p =>
    exact checked 2 0x8082 (fun step => Returns.prepend (.single step))
      (fun {s t} ret step done => ⟨s, t, .refl, ret, step, done⟩)
      mapped joins off fuel b decoded even (ex p rfl) ok

/-- The same permission checks apply to an intermediate block ending at
a call, store, branch or join point. The continuation need not return. -/
theorem checked_arrives_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {p : Permissions} {r : Nat → Word} {post : State → Prop}
    (even : off % 2 = 0) (ex : TextAccess p base code.size)
    (ok : b.checkedPre (some p) (fun s => CheckedArrives p s post) post
      ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    CheckedArrives p ⟨base + BitVec.ofNat 64 off, r, m⟩ post := by
  refine checked 4 0x8067 (p := p) (work := fun s => CheckedArrives p s post)
    ?_ ?_ mapped joins off fuel b decoded even ex ok
  · rintro s t step ⟨u, path, done⟩
    exact ⟨u, path.head step, done⟩
  · exact fun {_ t} _ step done => ⟨t, .single step, done⟩

end BtcLean.Impl.ISA.RV64
