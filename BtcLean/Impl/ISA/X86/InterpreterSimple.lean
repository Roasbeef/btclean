import BtcLean.Impl.ISA.Spend.ReadsNumber
import BtcLean.Impl.ISA.X86.InterpreterDup
import BtcLean.Impl.ISA.X86.InterpreterEqual
import BtcLean.Impl.ISA.X86.InterpreterEval
import BtcLean.Impl.ISA.X86.InterpreterHashRuns
import BtcLean.Impl.ISA.X86.InterpreterPushGrow
import BtcLean.Impl.ISA.X86.InterpreterShort
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode

/-!
  # The opcodes of the single-key templates on x86-64

  These opcodes are enough for P2PK, P2PKH and the hash check of P2SH. Each
  one has the contract that the loop asks for.

  Checked claims:
  * `pushRuns`, `dupRuns`, `equalRuns`, `equalVerifyRuns`, `checkSigRuns`:
    the handler has the result of the reference on every stack that passed
    the size check.
  * `evalSimple`: EvalScript agrees with the reference on every script of
    these opcodes, with at most 23 storage requests for each token.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Budgeted SimpleOpcode SimpleScript)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode ScriptError SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {op : UInt8} {cost cost' : Nat}

/-- A push of data. -/
theorem pushRuns (push : op.toNat ≤ 0x4e) : StackGrows 2 op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  rw [Script.Interpreter.Opcode.ofByte_of_le push] at done
  change Checking p H lib post S base start fs E mine k s.opCount (data :: s.stack) at done
  rw [← at_.items] at done
  have place : target op = evalEntry + 1754 := by
    rw [target, handlerPlace_push push]
    rfl
  have few := at_.few
  exact pushOpcode around.fixed
    (at_.stage.less (by have := growth_wide rows.length cap; omega)) (by omega) (place ▸ at_.site)
    at_.short at_.run done

/-- OP_DUP. -/
theorem dupRuns : StackGrows 3 0x76 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 6656) u := at_.site
  have few := at_.few
  change StackHandled p H lib post S base start fs E mine k
    (Script.Interpreter.applyShuffle .dup s) at done
  unfold Script.Interpreter.applyShuffle at done
  rw [← at_.items] at done
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · exact missingOne (o := 6656) around.fixed h (by decide) site done
  · rw [stackItems_snoc] at done
    refine dupOpcode around.fixed
      (h.less (k := k + 1 + growth (front ++ [row]).length cap + 1)
        (by have := growth_wide (front ++ [row]).length cap; omega)) (by omega) site ?_
    rw [stackItems_snoc]
    exact Checking.going around.fixed done

/-- OP_EQUAL. -/
theorem equalRuns : StackRuns 1 0x87 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 3342) u := at_.site
  change StackHandled p H lib post S base start fs E mine k
    (Script.Interpreter.equal false s) at done
  unfold Script.Interpreter.equal at done
  rw [← at_.items] at done
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · refine missingTwo (o := 3342) around.fixed h few (by decide) site ?_
    match rows, few with
    | [], _ => exact done
    | [_], _ => exact done
  · rw [stackItems_snoc, stackItems_snoc] at done
    refine equalOpcode around.services.compare around.services.answers around.fixed h site at_.one
      (.inl rfl) at_.opcode ?_
    rw [Compared, ite_eq_left rfl]
    exact Checking.going around.fixed done

/-- OP_EQUALVERIFY. -/
theorem equalVerifyRuns : StackRuns 1 0x88 := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 3342) u := at_.site
  change StackHandled p H lib post S base start fs E mine k
    (Script.Interpreter.equal true s) at done
  unfold Script.Interpreter.equal at done
  rw [← at_.items] at done
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · refine missingTwo (o := 3342) around.fixed h few (by decide) site ?_
    match rows, few with
    | [], _ => exact done
    | [_], _ => exact done
  · rw [stackItems_snoc, stackItems_snoc] at done
    refine equalOpcode around.services.compare around.services.answers around.fixed h site at_.one
      (.inr rfl) at_.opcode ?_
    rw [Compared, ite_eq_right (by decide)]
    by_cases same : second.bytes = row.bytes
    · simp only [same, decide_true, ↓reduceIte] at done ⊢
      exact done
    · simp only [same, decide_false, ↓reduceIte] at done ⊢
      exact done

/-- Only a bad DER signature stops a signature check. -/
theorem check_error {flags : Script.Flags} {ctx : CheckContext} {version : SigVersion}
    {code signature key : List UInt8} {e : ScriptError}
    (failed : Spend.checkSigAnswerBy flags ctx version code signature key = .error e) :
    e = .sigDer := by
  unfold Spend.checkSigAnswerBy Script.Interpreter.checkSignatureEncoding at failed
  split at failed
  · cases failed
    rfl
  · cases failed

/-- OP_CHECKSIG. -/
theorem checkSigRuns : EcdsaStackRuns 22 0xac := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post before around at_ _ done
  have h := at_.stage
  have site : EvalSite fs E (evalEntry + 3420) u := at_.site
  change StackHandled p H lib post S base start fs E mine k
    (Script.Interpreter.checkSig c false s) at done
  rcases two_rows rows with few | ⟨front, second, row, rfl⟩
  · unfold Script.Interpreter.checkSig at done
    rw [← at_.items] at done
    refine missingTwo (o := 3420) around.fixed h few (by decide) site ?_
    match rows, few with
    | [], _ => exact done
    | [_], _ => exact done
  · have stack := at_.items
    rw [stackItems_snoc, stackItems_snoc] at stack
    have ecdsa : c.sigVersion ≠ .tapscript := by
      intro eq
      rw [eq] at before
      cases before
    have code : Script.Interpreter.scriptCode c s = E.scriptCode := by
      rw [EvalCall.scriptCode, around.code, at_.separator]
      rfl
    rw [Spend.checkSig_answerBy c s (around.checker before) ecdsa stack.symm, code] at done
    refine checkOpcode around.services.sha around.services.secp around.services.faithful
      around.services.answers around.fixed (around.spend before) at_.within h site at_.opcode ?_
    cases answer : Spend.checkSigAnswerBy c.flags ctx c.sigVersion E.scriptCode second.bytes
        row.bytes with
    | ok bit =>
      rw [answer] at done
      exact Checking.going around.fixed done
    | error e =>
      obtain rfl := check_error answer
      rw [answer] at done
      exact done

/-- All opcodes of the single-key templates. -/
theorem simpleRuns (simple : SimpleOpcode op) : EcdsaRuns 22 op := by
  rcases simple with push | named
  · refine OpcodeRuns.ecdsa (OpcodeRuns.more (StackGrows.opcode ?_ (pushRuns push) ?_)
      (by decide)) <;>
      (rw [Script.Interpreter.Opcode.ofByte_of_le push]; exact id)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl | rfl
    · exact OpcodeRuns.ecdsa (OpcodeRuns.more (StackGrows.opcode id dupRuns) (by decide))
    · exact OpcodeRuns.ecdsa (OpcodeRuns.more (StackRuns.opcode id hashRuns) (by decide))
    · exact OpcodeRuns.ecdsa (OpcodeRuns.more (StackRuns.opcode id equalRuns) (by decide))
    · exact OpcodeRuns.ecdsa (OpcodeRuns.more (StackRuns.opcode id equalVerifyRuns) (by decide))
    · exact EcdsaStackRuns.opcode id checkSigRuns

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap tokens : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {weight : Int}

/-- EvalScript has the result of the reference interpreter on every script of
these opcodes. -/
theorem evalSimple (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base fs E exec out cap rows mine
      (k + (23 * tokens + wide rows.length)) u)
    (simple : SimpleScript tokens E.code) (few : rows.length ≤ 4000000)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine k
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
        (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalScript (fun _ => simpleRuns) services caller spend entry simple.budgeted few
    (Spend.eval_ne_invalidNumber (by rcases spend.ecdsa with eq | eq <;> rw [eq] <;> rfl)
      (fun _ => SimpleOpcode.not_readsNumber) simple.budgeted) next

end BtcLean.Impl.ISA.X86.Interpreter
