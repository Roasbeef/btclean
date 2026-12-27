import BtcLean.Impl.ISA.Core.StackGrowth
import BtcLean.Impl.ISA.RV64.CoreEvalAround
import BtcLean.Impl.ISA.RV64.CoreEvalBetween
import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.CoreEvalExecData
import BtcLean.Impl.ISA.RV64.CoreEvalTarget
import BtcLean.Impl.ISA.Spend.StatusCode

/-!
  # What one opcode has to prove on RV64

  The loop of EvalScript does the same work for every opcode: it reads the
  token, checks the payload size and the opcode count, rejects disabled
  opcodes, skips branches and checks the stack size. `OpcodeRuns` is what
  remains for the handler of one opcode. The proof of the loop for any
  script takes one such fact for each opcode of the script.

  A handler starts at `target op` in a state that satisfies `AtHandler`. It
  must continue in one of two ways, as the reference step `handle` says:
  * After success it reaches the size check at 484 with the new state.
  * After an error it reaches the common exit at 538 with the status of the
    error.

  Most opcodes change only the main stack and the opcode count. For them the
  simpler `StackRuns` or `StackGrows` is enough.

  `OpcodeRun` is the contract for one call of EvalScript. `OpcodeRuns` says
  that it holds for every call, with every signature version. `EcdsaRuns` is
  limited to the versions before tapscript. The opcodes with an ECDSA check
  need this limit. For the signature opcodes of a tapscript a proof gives
  `OpcodeRun` for the call that it is about, because the objects behind a
  Schnorr check are not part of `EvalAround`.

  Checked claims:
  * `OpcodeRuns.run`, `OpcodeRuns.ecdsa`: a proof for every call gives the
    other two forms.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open CoreSpend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (Reached handle)
open BtcLean.Script (Context ExecState Opcode ScriptError CheckContext)
open BtcLean.Secp256k1 (Point)

/-- The state in which the loop jumps to the handler of the opcode `op`. The
payload is `data`, and the token ends at the position `next` of the script.
The reference state `s` contains the new opcode count. -/
structure AtHandler {p : Permissions} (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (op : UInt8)
    (data : List UInt8) (next : Nat) (s : ExecState) (L : Layout) (u : State) : Prop where
  /-- The execution data of the caller. -/
  exec : EvalExec S E
  /-- The memory agrees with the reference state. -/
  between : Between H S base start E mine k u.mem s L
  /-- The payload vector holds the payload. -/
  payload : L.last = data
  /-- The payload is short. -/
  short : data.length ≤ 520
  /-- The reader is behind the token. -/
  cursor : E.cursor = E.data + word next
  /-- The token is in the script. -/
  inside : next ≤ E.code.length
  /-- A token has at least one byte. -/
  position : s.opcodePosition < next
  /-- Each open conditional had its own opcode. -/
  open_ : s.conditions.length ≤ s.opcodePosition
  /-- The current branch runs, or the opcode is conditional. -/
  reached : Reached op s
  /-- The opcode is not disabled. -/
  enabled : (Opcode.ofByte op).isDisabled = false
  /-- The stacks passed the last size check, or this is the first opcode. -/
  few : s.stack.length + s.altStack.length ≤ 4000000
  /-- The alternative stack starts empty, so it stays small. -/
  side : s.altStack.length ≤ 1000
  /-- The opcode count passed its check. A tapscript counts none. -/
  counted : s.opCount ≤ 201
  /-- The signature budget of a tapscript is a small number. -/
  budget : E.version = 3#64 → 0 ≤ s.validationWeight ∧ s.validationWeight < 2 ^ 63
  /-- The registers that hold for the whole loop. -/
  site : EvalSite (E.during s L) (target op) u
  /-- X11 holds the opcode. -/
  code : u.regs 11 = word op.toNat
  /-- So does X12. -/
  copy : u.regs 12 = word op.toNat
  /-- X8 holds the result of the token reader, which is one. -/
  one : u.regs 8 = 1
  /-- The opcode is also in the frame. -/
  opcode : readLE u.mem (E.sp + 204#64) 4 = word op.toNat

/-- After an error the machine is at the common exit with the result false.
The registers `r` were those of the handler. X25 and X26 hold both ends of the headers of
the alternative stack. If it has no element, the code may skip their release. -/
def ErrorExit (r : Nat → Word) (L : Layout) (t : State) : Prop :=
  (t.pc = evalEntry + 538 ∨ t.pc = evalEntry + 570 ∧ L.altRows = []) ∧
    (∀ j ∈ [2, 3, 4], t.regs j = r j) ∧
    t.regs 25 = L.altOut + word (24 * L.altRows.length) ∧ t.regs 26 = L.altOut ∧ t.regs 8 = 0

/-- Most errors go to the start of the exit. -/
theorem FailedAt.exit {r : Nat → Word} {L : Layout} {m : Memory} {t : State}
    (h : FailedAt r (L.altOut + word (24 * L.altRows.length)) L.altOut m t) : ErrorExit r L t :=
  ⟨.inl h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- What follows a handler that has the result of the reference. After
success the machine is at the size check. X25 and X26 then hold both ends of
the headers of the alternative stack, X20 the constant for the length of a
vector and X12 the number of elements on the main stack. After an error the
machine is at the common exit with the status, the same two pointers and the result false. -/
def Handled (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k : Nat) : Except ScriptError ExecState → Prop
  | .ok s => ∀ v L, EvalSite (E.during s L) (evalEntry + 484) v →
      v.regs 25 = L.altOut + word (24 * L.altRows.length) → v.regs 26 = L.altOut →
      v.regs 20 = third → v.regs 12 = word L.rows.length →
      Between H S base start E mine k v.mem s L → Served p lib post v
  | .error e => ∀ v r s L, EvalHold (E.during s L) r →
      ErrorExit r L v → readLE v.mem E.err 4 = word (Spend.statusCode e).toNat →
      Between H S base start E mine k v.mem s L → Served p lib post v

/-- In the call `E` the handler of the opcode `op` has the result of the
reference and makes at most `cost` requests for storage. The first opcode of a
script may see a stack with more than 1,000 elements. If it moves such a stack
to a larger block, then this request uses up more of the room, which is what
`wide` allows for. The operand may be
a number that is too long only if `long` holds, because Core reports this
with a C++ exception. -/
def OpcodeRunIf (long : Prop) (p : Permissions) (H : Heap (Data p)) (lib : Library)
    (S : Word × Nat) (base start : Memory) (E : EvalCall) (c : Context)
    (mine : List (Word × Nat)) (cost : Nat) (op : UInt8) : Prop :=
  ∀ {k : Nat} {data : List UInt8} {next : Nat} {s : ExecState} {L : Layout} {u : State}
    {post : State → Prop},
    AtHandler H S base start E mine (k + (cost + wide L.rows.length)) op data next s L u →
    (handle c op data next s = .error .invalidNumber → long) →
    Handled p H lib post S base start E mine k (handle c op data next s) → Served p lib post u

/-- The same without operands that are too long. This form needs no
assumption about exceptions. -/
abbrev OpcodeRun (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (E : EvalCall) (c : Context) (mine : List (Word × Nat)) (cost : Nat)
    (op : UInt8) : Prop :=
  OpcodeRunIf False p H lib S base start E c mine cost op

/-- The handler of the opcode `op` has the result of the reference in every
call. -/
def OpcodeRuns (cost : Nat) (op : UInt8) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
    {base start : Memory} {cell : Word} {E : EvalCall} {table tx cache : Word} {ctx : CheckContext}
    {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    {mine : List (Word × Nat)} {k : Nat} {data : List UInt8} {next : Nat} {s : ExecState}
    {L : Layout} {u : State} {post : State → Prop},
    EvalAround p H lib S base start cell E table tx cache ctx c encode pair →
    AtHandler H S base start E mine (k + (cost + wide L.rows.length)) op data next s L u →
    handle c op data next s ≠ .error .invalidNumber →
    Handled p H lib post S base start E mine k (handle c op data next s) → Served p lib post u

/-- The handler of the opcode `op` has the result of the reference in every
call before tapscript. -/
def EcdsaRuns (cost : Nat) (op : UInt8) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
    {base start : Memory} {cell : Word} {E : EvalCall} {table tx cache : Word} {ctx : CheckContext}
    {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    {mine : List (Word × Nat)},
    c.sigVersion.isPreTapscript = true →
    EvalAround p H lib S base start cell E table tx cache ctx c encode pair →
    OpcodeRun p H lib S base start E c mine cost op

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell table tx cache : Word} {E : EvalCall} {ctx : CheckContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {cost cost' : Nat} {op : UInt8}

/-- Less room is enough for a handler that needs less. -/
theorem AtHandler.less {k i next : Nat} {data : List UInt8} {s : ExecState} {L : Layout} {u : State}
    (h : AtHandler H S base start E mine i op data next s L u) (le : k ≤ i) :
    AtHandler H S base start E mine k op data next s L u :=
  { h with between := h.between.less le }

/-- A proof for every call holds for this one. -/
theorem OpcodeRuns.run (runs : OpcodeRuns cost op)
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair) :
    OpcodeRun p H lib S base start E c mine cost op := fun at_ => runs around at_

/-- It holds for every call before tapscript. -/
theorem OpcodeRuns.ecdsa (runs : OpcodeRuns cost op) : EcdsaRuns cost op :=
  fun _ around => runs.run around

/-- A handler may make fewer requests than allowed. -/
theorem OpcodeRunIf.more {long : Prop}
    (runs : OpcodeRunIf long p H lib S base start E c mine cost op) (le : cost ≤ cost') :
    OpcodeRunIf long p H lib S base start E c mine cost' op := by
  intro k data next s L u post at_ numbers done
  exact runs (at_.less (by omega)) numbers done

/-- The same without operands that are too long. -/
theorem OpcodeRun.more (runs : OpcodeRun p H lib S base start E c mine cost op)
    (le : cost ≤ cost') : OpcodeRun p H lib S base start E c mine cost' op :=
  OpcodeRunIf.more runs le

/-- A larger bound on the storage requests is also a bound. -/
theorem OpcodeRuns.more (runs : OpcodeRuns cost op) (le : cost ≤ cost') : OpcodeRuns cost' op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ numbers done
  exact runs around (at_.less (by omega)) numbers done

/-- The same for all calls before tapscript. -/
theorem EcdsaRuns.more (runs : EcdsaRuns cost op) (le : cost ≤ cost') : EcdsaRuns cost' op :=
  fun old around => OpcodeRun.more (runs old around) le

end BtcLean.Impl.ISA.RV64.CoreEval
