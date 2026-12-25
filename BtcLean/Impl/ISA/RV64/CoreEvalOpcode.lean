import BtcLean.Impl.ISA.RV64.CoreEvalBetween
import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.CoreEvalExecData
import BtcLean.Impl.ISA.RV64.CoreEvalServices
import BtcLean.Impl.ISA.RV64.CoreEvalSpend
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
  simpler `StackRuns` is enough.

  Checked claims:
  * This module states the contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open CoreSpend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (Reached handle)
open BtcLean.Script (Context ExecState Opcode ScriptError SpendContext)
open BtcLean.Secp256k1 (Point)

/-- The facts that hold during the whole call and do not mention its local
variables. The reference context `c` describes the same call. -/
structure EvalAround (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell : Word) (E : EvalCall) (table tx cache : Word) (ctx : SpendContext)
    (c : Context) (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    Prop where
  /-- The library functions and the tables. -/
  services : Services p H lib S base encode pair
  /-- The frame, the arguments and the script. -/
  fixed : EvalFixed p H lib S base start cell E
  /-- The signature checker, the flags and the version. -/
  spend : EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion
  /-- The script of the reference. -/
  code : E.code = c.script
  /-- The transaction checks of the reference. -/
  checker : c.checker = ctx.signatureChecker none none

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
  /-- The stacks passed the last size check. -/
  few : s.stack.length + s.altStack.length ≤ 1000
  /-- The opcode count passed its check. -/
  counted : s.opCount ≤ 201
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
      FailedAt r (L.altOut + word (24 * L.altRows.length)) L.altOut v.mem v →
      readLE v.mem E.err 4 = word (Spend.statusCode e).toNat →
      Between H S base start E mine k v.mem s L → Served p lib post v

/-- The handler of the opcode `op` has the result of the reference and makes
at most `cost` requests for storage. A number operand of more than four bytes
is excluded, because Core then throws an exception. -/
def OpcodeRuns (cost : Nat) (op : UInt8) : Prop :=
  ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
    {base start : Memory} {cell : Word} {E : EvalCall} {table tx cache : Word} {ctx : SpendContext}
    {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
    {mine : List (Word × Nat)} {k : Nat} {data : List UInt8} {next : Nat} {s : ExecState}
    {L : Layout} {u : State} {post : State → Prop},
    EvalAround p H lib S base start cell E table tx cache ctx c encode pair →
    AtHandler H S base start E mine (k + cost) op data next s L u →
    handle c op data next s ≠ .error .invalidNumber →
    Handled p H lib post S base start E mine k (handle c op data next s) → Served p lib post u

end BtcLean.Impl.ISA.RV64.CoreEval
