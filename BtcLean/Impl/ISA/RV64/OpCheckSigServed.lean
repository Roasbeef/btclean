import BtcLean.Impl.ISA.RV64.OpCheckSigLinked
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.OpCheckSigPush

/-!
  # The RV64 CHECKSIG opcode from its entry to its return

  The opcode takes the public key and the signature off the main stack. It
  returns with the answer of the Script rule. The answer is either a pushed
  Boolean or a script error.

  Checked claims:
  * The opcode reaches its return for every key, signature and stack depth.
  * A pushed item is the verdict of the Script rule for one ECDSA check.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Spend.TxRead (count)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {s : State}
  {ctx : SpendContext} {main : Word} {d e fee : Nat}

/-- The result of the opcode. The memory is the one at the entry with the
depth of the main stack after both pops. -/
def Returned (p : Permissions) (H : GoHeap) (a : StackArea) (c : Call) (main : Word) (d : Nat)
    (flags : Script.Flags) (sig : List UInt8) (answer : Except Script.ScriptError Bool)
    (spent : Nat) (m : Memory) (t : State) : Prop :=
  match answer with
  | .ok bit => Pushed p H a c main d bit spent m t
  | .error _ => ∃ failure, SigParse.fault flags sig = some failure ∧
      Rejected p H a c failure spent m t

/-- Every run of opcodeCheckSig returns with the answer of the Script rule for
one ECDSA signature check. -/
theorem Operands.served
    (ops : Operands p (a.sp - word 136) main c key.length sig.length d s)
    (env : Env p H S V E a c flags script sig key (storeLE 8 s.mem (c.vm + 296) (word d)))
    (frame : Frame p H S V E a c script sig key)
    (room : Room p main c d (storeLE 8 s.mem (c.vm + 296) (word d)))
    (keep : Span (a.Input p H (storeLE 8 s.mem (c.vm + 296) (word d)))
      (StackPush.slot main d) 24)
    (type : Span (a.Input p H (storeLE 8 s.mem (c.vm + 296) (word d))) btcdRV64TrueTypeBase
        btcdRV64TrueType.size ∧
      Mapped btcdRV64TrueTypeBase btcdRV64TrueType (storeLE 8 s.mem (c.vm + 296) (word d)))
    (code : Spend.Parses (script.drop c.cur.sep))
    (tx : Spend.TxRead.body (storeLE 8 s.mem (c.vm + 296) (word d)) (c.vm + 8) = ctx.tx.body)
    (index : c.index = ctx.index)
    (valid : c.index < count (storeLE 8 s.mem (c.vm + 296) (word d)) (c.vm + 8 + 8))
    (deep : 136 ≤ a.depth ∧ e ≤ a.depth)
    (left : checkCost H S V E a c (script.drop c.cur.sep) sig
        (storeLE 8 s.mem (c.vm + 296) (word d)) + H.charge 1 ≤
      H.room (storeLE 8 s.mem (c.vm + 296) (word d)))
    (covers : Digest.Covers p H S e fee) (calls : Calls p lib H S V E e fee) :
    Served p lib (Returned p H a c main d flags sig
      (checkSigAnswer flags ctx .base (script.drop c.cur.sep) sig key)
      (checkCost H S V E a c (script.drop c.cur.sep) sig
        (storeLE 8 s.mem (c.vm + 296) (word d)) + H.charge 1)
      (storeLE 8 s.mem (c.vm + 296) (word d))) s := by
  have held := frame.place.held
  have top := frame.top
  have low : a.sp - word 136 + 136 = a.sp := BitVec.sub_add_cancel _ _
  refine .block ops.pops fun t ⟨entry, slots, kept⟩ => ?_
  generalize storeLE 8 s.mem (c.vm + 296) (word d) = m at env room keep type tx valid left kept ⊢
  rw [low] at entry slots
  have step : a.Step H 0 m t.mem := .stack held fun x away =>
    kept x (held.off_low (k := 136) (n := 1240) away deep.1 (by omega))
  obtain ⟨body, ins, cost⟩ := env.tx_after
    (size := (Script.findAndDelete (script.drop c.cur.sep) (Script.pushEncoding sig)).length) step
  have cost : checkCost H S V E a c (script.drop c.cur.sep) sig t.mem =
      checkCost H S V E a c (script.drop c.cur.sep) sig m := by
    have eq : BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig t.mem =
        BaseVerify.callCost H S V (c.verify a.sp) (script.drop c.cur.sep) sig m :=
      congrArg (Removal.callCost H (script.drop c.cur.sep) sig + · + V.fee) cost
    rw [checkCost, checkCost, eq]
  have grown := step.grown.room
  refine (checkSig_linked entry (env.after frame step) slots frame code (body.trans tx) index
    (by rw [ins]; exact valid) (by omega) covers calls).bind fun u answered => ?_
  rw [cost] at answered
  generalize checkSigAnswer flags ctx .base (script.drop c.cur.sep) sig key = answer at answered ⊢
  generalize checkCost H S V E a c (script.drop c.cur.sep) sig m = spent at answered left ⊢
  cases answer with
  | ok bit =>
    have verdict : Verdict p H S V E a c flags script sig key bit spent t.mem u := answered
    have whole : a.Step H spent m u.mem := by
      have := step.trans verdict.paused.step
      rwa [Nat.zero_add] at this
    have since : Verdict p H S V E a c flags script sig key bit spent m u :=
      { verdict with paused := { verdict.paused with step := whole } }
    exact since.push frame env room keep type calls.digest deep.2 (by
      have := whole.grown.room
      omega)
  | error _ =>
    obtain ⟨failure, broken, done⟩ := answered
    have whole := step.trans done.step
    refine .done ⟨failure, broken, { done with
      outcome := done.outcome.since step.grown
      step := ⟨⟨whole.grown.live, by have := whole.grown.room; omega⟩, whole.kept⟩ }⟩

end BtcLean.Impl.ISA.RV64.OpCheckSig
