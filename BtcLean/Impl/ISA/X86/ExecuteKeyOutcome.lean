import BtcLean.Impl.ISA.X86.ExecuteFalseReturn
import BtcLean.Impl.ISA.X86.ExecuteKeyCheckSig
import BtcLean.Impl.ISA.X86.ExecuteResumed
import BtcLean.Impl.ISA.X86.ExecuteTopItem
import BtcLean.Impl.ISA.X86.ExecuteUnlockLoop
import BtcLean.Impl.ISA.Spend.AnswerVerdict
import BtcLean.Impl.ISA.Spend.DerFields
import BtcLean.Impl.ISA.Spend.SignatureParse

/-!
  # The outcomes of a signature check in btcd's x86-64 engine

  Checked claims:
  * The caller of Execute sees nil exactly if the script passes.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- The item that opcodeCheckSig pushes. -/
def verdictItem (bit : Bool) : List UInt8 := if bit then [1] else []

/-- Its Script Boolean is the verdict. -/
theorem verdictItem_bool (bit : Bool) : Script.castToBool (verdictItem bit) = bit := by
  cases bit <;> rfl

/-- A btcd error value for the first broken DER rule. -/
def DerError (flags : Script.Flags) (sig : List UInt8) (value : Word) (m : Memory) : Prop :=
  ∃ failure, Spend.derFault flags sig = some failure ∧
    Spend.ErrorAt m value (word failure.code) failure.message.2.1 failure.message.2.2

/-- What the dispatcher finds when opcodeCheckSig returns to it. The opcode
started in memory `start` with `d + 2` items on the stack. For a Boolean answer
it leaves `d + 1` items with the verdict on top. -/
def CheckSigReturned (p : Permissions) (live : Word → Prop) (old fs vm main g : Word) (d : Nat)
    (flags : Script.Flags) (sig : List UInt8) (answer : Except Script.ScriptError Bool)
    (start : Memory) (t : State) : Prop :=
  t.pc = btcdAMD64DispatchOpcodeBase + 2543 ∧ t.regs 4 = child old + (-64) ∧ t.regs 14 = g ∧
  t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ CallersKept live old vm start t.mem ∧
  match answer with
  | .error _ => t.regs 0 = btcdAMD64ErrorITabBase ∧ DerError flags sig (t.regs 3) t.mem
  | .ok bit => t.regs 0 = 0 ∧ SliceAt t.mem (vm + 288) main (word (d + 1)) 1003 ∧
      ∃ buf cap, SliceAt t.mem (StackPush.slot main d) buf (word (verdictItem bit).length) cap ∧
        TopItem p (fun _ => True) old vm buf (verdictItem bit) t.mem

/-- After the opcode, the engine drops the empty alternate stack. The runtime
converts the resulting error value and keeps the top item. If the item is
false, it converts one more error value. -/
def Closes (p : Permissions) (live : Word → Prop) (respond : State → Option State) (m : Memory)
    (old fs vm main bp ra g : Word) (d : Nat) (t : State) : Prop :=
  ∃ during, DropLive live during old vm (StackPush.slot main d) ∧
    Span during (readLE t.mem (StackPush.slot main d + 0) 8)
      (readLE t.mem (StackPush.slot main d + 8) 8).toNat ∧
    Runtime p respond during t ∧
    ∀ u, ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t u →
      ObservedAt live m old fs vm bp ra g 0 d u →
      ∃ last, RejectLive live last old vm ∧ Runtime p respond last u

/-- What the caller of Execute observes for the answer of the Script rule. A
Boolean gives nil for true and an error value for false. A signature encoding
error comes back as that error. -/
def KeyReturned (live : Word → Prop) (m : Memory) (old fs vm bp ra g : Word) (d : Nat)
    (flags : Script.Flags) (sig : List UInt8) (answer : Except Script.ScriptError Bool)
    (t : State) : Prop :=
  match answer with
  | .ok true => AcceptedAt live m old fs vm bp ra g true d t
  | .ok false => RejectedAt live m old fs vm bp ra g false d t
  | .error _ => t.pc = ra ∧ t.regs 4 = old + 208 ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧
      t.fsBase = fs ∧ t.regs 0 = btcdAMD64ErrorITabBase ∧ DerError flags sig (t.regs 3) t.mem ∧
      Preserved live old 296 m t.mem

variable {live : Word → Prop} {m : Memory} {old fs vm bp ra g : Word} {d : Nat}
  {flags : Script.Flags} {sig : List UInt8} {answer : Except Script.ScriptError Bool} {t : State}

/-- The caller continues at its link with its stack pointer. It sees nil
exactly if the script passes. -/
theorem KeyReturned.verdict (h : KeyReturned live m old fs vm bp ra g d flags sig answer t) :
    t.pc = ra ∧ t.regs 4 = old + 208 ∧ (t.regs 0 == 0) = Spend.passes answer := by
  cases answer with
  | ok bit =>
    cases bit with
    | true => exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
    | false => exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | error _ =>
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2.2.2.2.1]
    rfl

end BtcLean.Impl.ISA.X86.Execute
