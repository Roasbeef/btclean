import BtcLean.Impl.ISA.RV64.ExecutePushRun
import BtcLean.Impl.ISA.RV64.ExecuteKeyCheckSig
import BtcLean.Impl.ISA.RV64.OpCheckSigEngine
import BtcLean.Impl.ISA.Spend.AnswerVerdict

/-!
  # The runtime calls of the RV64 engine around a signature check
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- After the opcode, the engine drops the empty alternate stack. The runtime
converts the resulting error value and keeps the top item. If the item is
false, it converts one more error value. -/
def Closes (p : Permissions) (live : Word → Prop) (respond : State → Option State) (m : Memory)
    (old vm main ra g : Word) (d : Nat) (t : State) : Prop :=
  ∃ during, DropLive live during old vm main ∧
    (Span during (readLE t.mem (StackPush.slot main d + 0) 8)
        (readLE t.mem (StackPush.slot main d + 8) 8).toNat ∧
      Span during (StackPush.slot main d) 24) ∧
    Runtime p respond during t ∧
    ∀ prior u, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 t u →
      SavedCalls prior (base old) vm ra → Preserved live old 296 m prior →
      PoppedStack prior (base old) vm g d false u →
      ∃ finalLive, RejectLive live finalLive old vm ∧ Runtime p respond finalLive u

/-- The runtime calls of Execute for a key script. The first one happens at the
switch to the locking script. Next come the calls of the opcode, which need
room in the heap, and the calls of the final stack check. At the opcode, the
engine still holds the arguments of NewEngine, so the room depends only on the
transaction and the two scripts. -/
def KeyCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (S V E : Service) (a : StackArea) (m : Memory) (r : Nat → Word)
    (old vm pair main ra script cap : Word) (pos d : Nat) (flags : Script.Flags)
    (ctx : SpendContext) (pk : List UInt8) (sig key : Script.Token) (start : State) : Prop :=
  let c := engineCall r vm pair script cap pos sig key
  ∃ protect, DropLive live protect old vm main ∧ Span protect pair 48 ∧
    Span protect main (24 * (d + 1)) ∧ Runtime p respond protect start ∧
    ∀ u step w, ViaConversion p protect respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 start u →
      CheckedTrace p u w →
      AtCheckSig p live m old vm main ra (r 27) (r 10) 1 pk key.byteSize (r 12).toNat (d + 2)
        1 0 step w →
      Locked vm pair start.mem w.mem →
      Ready H S V E a c live old main pk sig.data d w.mem ∧
      ∀ t bit, Stepped p H a c live m old main ra (r 10) 1 pk key.byteSize (r 12).toNat 1 0 d
          flags sig.data (Spend.checkSigAnswer flags ctx .base pk sig.data key.data)
          (checkCost H S V E a c pk sig.data (storeLE 8 w.mem (vm + 296) (word d)) + H.charge 1)
          (storeLE 8 w.mem (vm + 296) (word d)) t →
        Spend.checkSigAnswer flags ctx .base pk sig.data key.data = .ok bit →
        Closes p live respond m old vm main ra (r 27) d t

/-- What the caller of Execute observes for the answer of the Script rule. A
Boolean gives nil for true and an error value for false. A signature encoding
error comes back as that error. -/
def KeyReturned (live : Word → Prop) (m : Memory) (old vm ra g : Word) (d : Nat)
    (flags : Script.Flags) (sig : List UInt8) (answer : Except Script.ScriptError Bool)
    (t : State) : Prop :=
  match answer with
  | .ok bit => PushReturned live m old vm ra g d bit t
  | .error _ => t.pc = ra ∧ t.regs 2 = old + 200 ∧ t.regs 27 = g ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧
      (∃ failure, Spend.derFault flags sig = some failure ∧ Spend.ErrorAt t.mem (t.regs 11)
        (word failure.code) failure.message.1 failure.message.2.2) ∧
      Preserved live old 296 m t.mem

/-- The caller sees nil exactly if the script passes. -/
theorem KeyReturned.verdict {live : Word → Prop} {m : Memory} {old vm ra g : Word} {d : Nat}
    {flags : Script.Flags} {sig : List UInt8} {answer : Except Script.ScriptError Bool}
    {t : State} (h : KeyReturned live m old vm ra g d flags sig answer t) :
    (t.regs 10 == 0) = Spend.passes answer := by
  cases answer with
  | ok bit =>
    have h : PushReturned live m old vm ra g d bit t := h
    rw [h.2.2.2.2.2.2]
    cases bit <;> rfl
  | error _ =>
    rw [h.2.2.2.1]
    rfl

end BtcLean.Impl.ISA.RV64.OpCheckSig
