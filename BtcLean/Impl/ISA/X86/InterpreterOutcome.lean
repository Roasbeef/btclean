import BtcLean.Impl.ISA.Spend.SimpleStep
import BtcLean.Impl.ISA.Spend.StatusCode
import BtcLean.Impl.ISA.X86.InterpreterShort
import BtcLean.Impl.ISA.X86.InterpreterCounted
import BtcLean.Impl.ISA.X86.InterpreterServices
import BtcLean.Impl.ISA.X86.InterpreterDispatch
import BtcLean.Impl.ISA.X86.InterpreterDup
import BtcLean.Impl.ISA.X86.InterpreterEqual
import BtcLean.Impl.ISA.X86.InterpreterPushGrow

/-!
  # Every opcode of a simple script

  A handler either returns to the end of the loop with a new stack or leaves
  the loop with a status. Both are the outcome of the reference step.

  Checked claims:
  * Each of the five counted opcodes has the reference outcome on every
    stack of at most 1024 elements.
  * A failed signature check always has the status for a bad DER signature.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion SpendContext ScriptError)
open BtcLean.Secp256k1 (Point)

/-- The interpreter goes on with the reference stack, or it fails with the
reference status. -/
def Outcome (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) : Except ScriptError (List (List UInt8)) → Prop
  | .ok stack => Checking p H lib post S base start fs E mine k n stack
  | .error e => Failing p H lib post S base start fs E mine k (Spend.statusCode e).toNat

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last data : List UInt8}
  {rows : List StackRow} {u : State} {post : State → Prop} {op : UInt8}
  {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {check : List UInt8 → List UInt8 → Except ScriptError Bool}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- Only a bad DER signature stops a signature check. -/
theorem check_error {code signature key : List UInt8} {e : ScriptError}
    (failed : Spend.checkSigAnswer flags ctx version code signature key = .error e) :
    e = .sigDer := by
  unfold Spend.checkSigAnswer Script.Interpreter.checkSignatureEncoding at failed
  split at failed
  · cases failed
    rfl
  · cases failed

/-- OP_DUP. -/
private theorem dupStep (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap rows [])
    (few : rows.length ≤ 1024) (site : EvalSite fs E (handler 0x76) u)
    (next : Outcome p H lib post S base start fs E mine k n
      (Spend.simpleEffect check 0x76 data (stackItems rows))) : Served p lib post u := by
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · exact missingOne (o := 6656) fixed h (by decide) site next
  · rw [stackItems_snoc] at next
    refine dupOpcode fixed (h.fewer (k := k + 3) (j := 19)) few site ?_
    rw [stackItems_snoc]
    exact Checking.going fixed next

/-- OP_HASH160. -/
private theorem hashStep (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap rows [])
    (site : EvalSite fs E (handler 0xa9) u) (code : u.regs 6 = word 0xa9)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word 0xa9)
    (next : Outcome p H lib post S base start fs E mine k n
      (Spend.simpleEffect check 0xa9 data (stackItems rows))) : Served p lib post u := by
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · exact missingOne (o := 2564) fixed h (by decide) site next
  · rw [stackItems_snoc] at next
    exact hashOpcode services.sha services.ripemd fixed (h.fewer (k := k + 2) (j := 20)) site code
      opcode (Checking.going fixed next)

/-- A stack has at most one element or two at its top. -/
private theorem two_rows (rows : List StackRow) :
    rows.length ≤ 1 ∨ ∃ front second row, rows = front ++ [second] ++ [row] := by
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · exact .inl (by simp)
  rcases List.eq_nil_or_concat' front with rfl | ⟨front, second, rfl⟩
  · exact .inl (by simp)
  · exact .inr ⟨front, second, row, rfl⟩

/-- OP_EQUAL. -/
private theorem equalStep (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap rows [])
    (site : EvalSite fs E (handler 0x87) u) (one : u.regs 13 = 1)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word 0x87)
    (next : Outcome p H lib post S base start fs E mine k n
      (Spend.simpleEffect check 0x87 data (stackItems rows))) : Served p lib post u := by
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · refine missingTwo (o := 3342) fixed h few (by decide) site ?_
    match rows, few with
    | [], _ => exact next
    | [_], _ => exact next
  · rw [stackItems_snoc, stackItems_snoc] at next
    refine equalOpcode services.compare services.answers fixed (h.fewer (k := k + 1) (j := 21)) site
      one (.inl rfl) opcode ?_
    rw [Compared, ite_eq_left rfl]
    exact Checking.going fixed next

/-- OP_EQUALVERIFY. -/
private theorem verifyStep (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap rows [])
    (site : EvalSite fs E (handler 0x88) u) (one : u.regs 13 = 1)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word 0x88)
    (next : Outcome p H lib post S base start fs E mine k n
      (Spend.simpleEffect check 0x88 data (stackItems rows))) : Served p lib post u := by
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · refine missingTwo (o := 3342) fixed h few (by decide) site ?_
    match rows, few with
    | [], _ => exact next
    | [_], _ => exact next
  · rw [stackItems_snoc, stackItems_snoc] at next
    refine equalOpcode services.compare services.answers fixed (h.fewer (k := k + 1) (j := 21)) site
      one (.inr rfl) opcode ?_
    rw [Compared, ite_eq_right (by decide)]
    change Outcome p H lib post S base start fs E mine k n
      (if second.bytes = row.bytes then .ok (stackItems front) else .error .equalVerify) at next
    by_cases same : second.bytes = row.bytes
    · rw [ite_eq_left same] at next
      rw [ite_eq_left (by simp [same])]
      exact next
    · rw [ite_eq_right same] at next
      rw [ite_eq_right (by simp [same])]
      exact next

/-- OP_CHECKSIG. -/
private theorem checkStep (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap rows [])
    (site : EvalSite fs E (handler 0xac) u)
    (opcode : readLE u.mem (E.sp + 180#64) 4 = word 0xac)
    (next : Outcome p H lib post S base start fs E mine k n
      (Spend.simpleEffect (Spend.checkSigAnswer flags ctx version E.scriptCode) 0xac data
        (stackItems rows))) : Served p lib post u := by
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · refine missingTwo (o := 3420) fixed h few (by decide) site ?_
    match rows, few with
    | [], _ => exact next
    | [_], _ => exact next
  · rw [stackItems_snoc, stackItems_snoc] at next
    refine checkOpcode services.sha services.secp services.faithful services.answers fixed spend
      within h site opcode ?_
    change Outcome p H lib post S base start fs E mine k n
      ((Spend.checkSigAnswer flags ctx version E.scriptCode second.bytes row.bytes).map
        fun ok => Script.Interpreter.encodeBool ok :: stackItems front) at next
    cases answer : Spend.checkSigAnswer flags ctx version E.scriptCode second.bytes row.bytes with
    | ok bit =>
      rw [answer] at next
      exact Checking.going fixed next
    | error e =>
      obtain rfl := check_error answer
      rw [answer] at next
      exact next

/-- A handler has the outcome of the reference step. -/
theorem namedOpcode (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base start fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (within : E.separator ≤ E.code.length)
    (h : Stage H S base start E mine (k + 22) u.mem n old room last out cap rows [])
    (few : rows.length ≤ 1024) (named : Named op.toNat)
    (site : EvalSite fs E (handler op.toNat) u) (one : u.regs 13 = 1)
    (code : u.regs 6 = word op.toNat) (opcode : readLE u.mem (E.sp + 180#64) 4 = word op.toNat)
    (next : Outcome p H lib post S base start fs E mine k n
      (Spend.simpleEffect (Spend.checkSigAnswer flags ctx version E.scriptCode) op data
        (stackItems rows))) : Served p lib post u := by
  simp only [Named, List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with eq | eq | eq | eq | eq
  · obtain rfl : op = 0x76 := UInt8.toNat_inj.mp eq
    exact dupStep fixed h few site next
  · obtain rfl : op = 0xa9 := UInt8.toNat_inj.mp eq
    exact hashStep services fixed h site code opcode next
  · obtain rfl : op = 0x87 := UInt8.toNat_inj.mp eq
    exact equalStep services fixed h site one opcode next
  · obtain rfl : op = 0x88 := UInt8.toNat_inj.mp eq
    exact verifyStep services fixed h site one opcode next
  · obtain rfl : op = 0xac := UInt8.toNat_inj.mp eq
    exact checkStep services fixed spend within h site opcode next

end BtcLean.Impl.ISA.X86.Interpreter
