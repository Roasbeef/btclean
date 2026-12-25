import BtcLean.Impl.ISA.X86.OpCheckSigReached

/-!
  # The runtime calls of the x86-64 engine around a signature check
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine (Runtime child)

/-- The runtime calls of Execute for a key script. The first one happens at the
switch to the locking script. Next come the calls of the opcode, which need
room in the heap, and the calls of the final stack check. These find the item
that the opcode has pushed. The heap counts the item as in use, so the runtime
keeps it. -/
def KeyCalls (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (fee shaFee checkFee askFee depth : Nat) (m : Memory)
    (old fs vm pair main ra script sigCap : Word) (r : Nat → Word) (bytes pk : List UInt8)
    (pos d : Nat) (flags : Script.Flags) (ctx : SpendContext) (sig key : Script.Token)
    (s : State) : Prop :=
  let q := operands r vm script sigCap pos sig key
  ∃ protect, SwitchLive live protect old vm pair main ∧ Span protect main (24 * (d + 1)) ∧
    Runtime p respond protect (invoke s ra) ∧
    ∀ u w v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) u → CheckedTrace p u v →
      KeyCall p live m old fs vm pair main ra script sigCap r bytes pk pos d sig key s.mem w v →
      Ready p H fee shaFee checkFee askFee depth live old pair main r q pk sig.data v.mem ∧
      ∀ t bit, checkSigAnswer flags ctx .base pk sig.data key.data = .ok bit →
        CheckSigReturned p live old fs vm main (r 14) d flags sig.data (.ok bit) v.mem t →
        Returned p H vm main d flags sig.data (.ok bit) v t →
        GoEffect p writerAssert H (child old - 72) (late old vm main d)
          (opcodeCost H fee shaFee checkFee askFee q (cursor pair r) pk sig.data v.mem) v.mem
          t.mem →
        Closes p live respond m old fs vm main (r 5) ra (r 14) d t

end BtcLean.Impl.ISA.X86.OpCheckSig
