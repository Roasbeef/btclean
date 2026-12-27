import BtcLean.Impl.ISA.RV64.CoreEvalFailing
import BtcLean.Impl.ISA.RV64.CoreEvalOpcode
import BtcLean.Impl.ISA.RV64.CoreEvalResume

/-!
  # Opcodes that work on the main stack on RV64

  Most opcodes read and change only the main stack. Their proofs do not have
  to mention the other parts of the state. This is possible because the loop
  can count the changes from the start of the handler and allow only changes
  to the payload and the main stack.

  Checked claims:
  * `StackGrows.opcode`, `StackRuns.opcode`: the simpler fact about such an
    opcode is enough for the loop.
  * `EcdsaStackRuns.opcode`: the same for an opcode with an ECDSA check, in
    a call before tapscript.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open CoreSpend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (separatorByte Special)
open BtcLean.Script (Context ExecState Opcode ScriptError CheckContext)
open BtcLean.Secp256k1 (Point)

/-- The state in which the loop jumps to the handler of the opcode `op`, as
far as an opcode on the main stack needs it. The local variables of the loop
are now those of `E`. -/
structure AtStack {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (op : UInt8)
    (old : Word) (room : Nat) (data : List UInt8) (out : Word) (cap : Nat) (rows : List StackRow)
    (s : ExecState) (u : State) : Prop where
  /-- The frame, the payload, the main stack and the storage. -/
  stage : Stage H S base start E mine k u.mem s.opCount old room data out cap rows []
  /-- The main stack of the reference. -/
  items : stackItems rows = s.stack
  /-- The current branch runs. -/
  run : E.closed = 18446744073709551615#64
  /-- The reference agrees. -/
  live : s.conditions.all id = true
  /-- The code after the last separator is the same. -/
  separator : E.separator = separatorByte s
  /-- The separator is in the script. -/
  within : E.separator ≤ E.code.length
  /-- The payload is short. -/
  short : data.length ≤ 520
  /-- The stack passed the last size check, or this is the first opcode. -/
  few : rows.length ≤ 4000000
  /-- The opcode count passed its check. -/
  counted : s.opCount ≤ 201
  /-- The registers that hold for the whole loop. -/
  site : EvalSite E (target op) u
  /-- X11 holds the opcode. -/
  code : u.regs 11 = word op.toNat
  /-- So does X12. -/
  copy : u.regs 12 = word op.toNat
  /-- X8 holds the result of the token reader, which is one. -/
  one : u.regs 8 = 1
  /-- The opcode is also in the frame. -/
  opcode : readLE u.mem (E.sp + 204#64) 4 = word op.toNat

/-- What follows a handler that has changed the main stack and the opcode
count as the reference says, or has failed with the same error. -/
def StackHandled (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k : Nat) : Except ScriptError ExecState → Prop
  | .ok s => Checking p H lib post S base start E mine k s.opCount s.stack
  | .error e => Failing p H lib post S base start E mine k (Spend.statusCode e).toNat

/-- The handler of an opcode on the main stack has the result of the
reference and makes at most `cost` requests for storage. As in `OpcodeRuns`,
a number operand that is too long is excluded. -/
def StackRuns (cost : Nat) (op : UInt8) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
    {base start : Memory} {cell : Word} {E : EvalCall} {table tx cache : Word} {ctx : CheckContext}
    {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    {mine : List (Word × Nat)} {k : Nat} {old : Word} {room : Nat} {data : List UInt8}
    {out : Word} {cap : Nat} {rows : List StackRow} {next : Nat} {s : ExecState} {u : State}
    {post : State → Prop},
    EvalAround p H lib S base start cell E table tx cache ctx c encode pair →
    AtStack H S base start E mine (k + cost) op old room data out cap rows s u →
    Script.Interpreter.execute c data next (Opcode.ofByte op) s ≠ .error .invalidNumber →
    StackHandled p H lib post S base start E mine k
      (Script.Interpreter.execute c data next (Opcode.ofByte op) s) → Served p lib post u

/-- The same for an opcode that may push more than it pops. If the block of
the stack is full, then the new block uses up room by its size. Every other
opcode that pushes has popped an element before. -/
def StackGrows (cost : Nat) (op : UInt8) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
    {base start : Memory} {cell : Word} {E : EvalCall} {table tx cache : Word} {ctx : CheckContext}
    {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    {mine : List (Word × Nat)} {k : Nat} {old : Word} {room : Nat} {data : List UInt8}
    {out : Word} {cap : Nat} {rows : List StackRow} {next : Nat} {s : ExecState} {u : State}
    {post : State → Prop},
    EvalAround p H lib S base start cell E table tx cache ctx c encode pair →
    AtStack H S base start E mine (k + (cost + wide rows.length)) op old room data out cap rows s
      u →
    Script.Interpreter.execute c data next (Opcode.ofByte op) s ≠ .error .invalidNumber →
    StackHandled p H lib post S base start E mine k
      (Script.Interpreter.execute c data next (Opcode.ofByte op) s) → Served p lib post u

/-- `StackRuns` for an opcode that needs the objects behind an ECDSA check. The
call has a signature version before tapscript. -/
def EcdsaStackRuns (cost : Nat) (op : UInt8) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
    {base start : Memory} {cell : Word} {E : EvalCall} {table tx cache : Word} {ctx : CheckContext}
    {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    {mine : List (Word × Nat)} {k : Nat} {old : Word} {room : Nat} {data : List UInt8}
    {out : Word} {cap : Nat} {rows : List StackRow} {next : Nat} {s : ExecState} {u : State}
    {post : State → Prop},
    c.sigVersion.isPreTapscript = true →
    EvalAround p H lib S base start cell E table tx cache ctx c encode pair →
    AtStack H S base start E mine (k + cost) op old room data out cap rows s u →
    Script.Interpreter.execute c data next (Opcode.ofByte op) s ≠ .error .invalidNumber →
    StackHandled p H lib post S base start E mine k
      (Script.Interpreter.execute c data next (Opcode.ofByte op) s) → Served p lib post u

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out : Word} {E : EvalCall} {table tx cache : Word}
  {ctx : CheckContext} {c : Context} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {mine : List (Word × Nat)} {k j n room cap cost : Nat}
  {last : List UInt8} {rows : List StackRow} {s : ExecState} {L : Layout} {op : UInt8}
  {stack : List (List UInt8)} {post : State → Prop} {data : List UInt8} {next : Nat} {u : State}

/-- Less room is enough for a handler that needs less. -/
theorem AtStack.less {i : Nat} (h : AtStack H S base start E mine i op old room data out cap rows s
    u) (le : k ≤ i) : AtStack H S base start E mine k op old room data out cap rows s u :=
  { h with stage := h.stage.less le }

/-- The loop passes the state on to a proof about the main stack and takes
the new state back. The proof may use a fact `known` about the result. -/
theorem from_stack {known : Except ScriptError ExecState → Prop}
    (plain : ¬Special (Opcode.ofByte op))
    (unsigned : Spend.Signing (Opcode.ofByte op) → c.sigVersion.isPreTapscript = true)
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (at_ : AtHandler H S base start E mine (k + cost) op data next s L u)
    (runs : ∀ {start : Memory} {E : EvalCall} {mine : List (Word × Nat)},
      EvalAround p H lib S base start cell E table tx cache ctx c encode pair →
      AtStack H S base start E mine (k + cost) op L.old L.room data L.out L.cap L.rows s u →
      known (Script.Interpreter.execute c data next (Opcode.ofByte op) s) →
      StackHandled p H lib post S base start E mine k
        (Script.Interpreter.execute c data next (Opcode.ofByte op) s) → Served p lib post u)
    (fact : known (Spend.handle c op data next s))
    (done : Handled p H lib post S base start E mine k (Spend.handle c op data next s)) :
    Served p lib post u := by
  have live : s.conditions.all id = true := by
    refine at_.reached.resolve_right fun cond => plain ?_
    generalize Opcode.ofByte op = o at cond
    cases o <;> trivial
  have between := at_.between
  have items := between.items
  have payload := at_.payload
  subst payload
  have few := at_.few
  rw [← items, stackItems_length] at few
  have handled : Spend.handle c op L.last next s =
      Script.Interpreter.execute c L.last next (Opcode.ofByte op) s := by
    rw [Spend.handle, ite_eq_left live]
  have fixed := around.fixed
  have exec := at_.exec
  refine runs (E := (E.during s L).owning L.blocks) (start := u.mem) (mine := L.altBlocks ++ mine)
    (around.owning (between.stage.fixed fixed.during))
    ⟨between.stage.restart, items, EvalCall.during_closed (E := E) (L := L) live, live, rfl,
      between.within, at_.short, by omega, at_.counted, ⟨at_.site.1, at_.site.2⟩, at_.code,
      at_.copy, at_.one, at_.opcode⟩ (handled ▸ fact) ?_
  rw [handled] at done
  cases result : Script.Interpreter.execute c L.last next (Opcode.ofByte op) s with
  | ok s' =>
    rw [result] at done handled
    have same : s' = { s with stack := s'.stack, opCount := s'.opCount } :=
      Spend.handle_only plain unsigned live handled
    intro v old' room' last' out' cap' rows' site r25 r26 r20 r12 items' stage
    have hold : EvalHold (E.during { s with stack := s'.stack, opCount := s'.opCount }
      (L.main old' room' last' out' cap' rows')) v.regs := site.hold
    rw [← same] at hold
    refine done v (L.main old' room' last' out' cap' rows') ⟨site.pc, hold⟩ r25 r26 r20 r12 ?_
    have whole := between.resume (z := E.cursor) fixed exec items' stage
    rwa [← same] at whole
  | error e =>
    rw [result] at done
    intro v r n' old' room' last' out' cap' rows' hold failed status stage
    exact done v r { s with stack := stackItems rows', opCount := n' }
      (L.main old' room' last' out' cap' rows') hold (FailedAt.exit failed) status
      (between.resume (z := E.cursor) fixed exec rfl stage)

/-- A proof about the main stack is enough for the loop. The signature
opcodes also change the signature budget of a tapscript. -/
theorem StackGrows.opcode (plain : ¬Special (Opcode.ofByte op)) (runs : StackGrows cost op)
    (unsigned : ¬Spend.Signing (Opcode.ofByte op) := by exact id) : OpcodeRuns cost op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ numbers done
  exact from_stack (known := (· ≠ .error .invalidNumber)) plain (absurd · unsigned) around at_ runs
    numbers done

/-- An opcode that does not grow the stack needs no room for this. -/
theorem StackRuns.grows (runs : StackRuns cost op) : StackGrows cost op :=
  fun around at_ => runs around (at_.less (by omega))

/-- So its proof is enough for the loop. -/
theorem StackRuns.opcode (plain : ¬Special (Opcode.ofByte op)) (runs : StackRuns cost op)
    (unsigned : ¬Spend.Signing (Opcode.ofByte op) := by exact id) : OpcodeRuns cost op :=
  StackGrows.opcode plain (StackRuns.grows runs) unsigned

/-- The same for an opcode with an ECDSA check. -/
theorem EcdsaStackRuns.opcode (plain : ¬Special (Opcode.ofByte op))
    (runs : EcdsaStackRuns cost op) : EcdsaRuns cost op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine old around k data next s L
    u post at_ numbers done
  exact from_stack (known := (· ≠ .error .invalidNumber)) plain (fun _ => old) around
    (at_.less (k := k + cost) (by omega)) (runs old) numbers done

/-- A proof for every version holds before tapscript. -/
theorem StackRuns.ecdsa (runs : StackRuns cost op) : EcdsaStackRuns cost op :=
  fun _ around => runs around

end BtcLean.Impl.ISA.RV64.CoreEval
