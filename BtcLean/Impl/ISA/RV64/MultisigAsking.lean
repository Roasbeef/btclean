import BtcLean.Impl.ISA.RV64.MultisigPassed

/-!
  # The walk of btcd's RV64 opcodeCheckMultiSig asks about a key

  When the signature of a pair has parsed, now or in an earlier pass, the
  opcode checks the encoding of the key. The slices of the pair and the hash
  type are in the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame words of a pass over a signature that is not empty. -/
def holdWords (c : Call) (keys sigs src : Word) (cap size i j : Nat) (key sig : Item) :
    List (Nat × Word) :=
  (208, word key.bytes.length) :: (336, key.ptr) :: (216, word key.cap) :: (320, sig.ptr) ::
    (152, word (sig.bytes.length - 1)) :: (176, word sig.cap) ::
      passWords c keys sigs src cap size i j

/-- The state at the call of the encoding check for the key. -/
structure Asking (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start : Memory) (keys sigs : Word) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (cost i j : Nat) (key sig : Item)
    (method : UInt8) (s : State) : Prop where
  /-- Execution is at the first instruction of the check. -/
  pc : s.pc = btcdRV64CheckPubKeyEncodingBase
  /-- The return link. -/
  back : s.regs 1 = btcdRV64OpCheckMultiSigBase + 1940
  /-- The frame. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The engine. -/
  engine : s.regs 10 = c.vm
  /-- The key. -/
  slice : s.regs 11 = key.ptr ∧ s.regs 12 = word key.bytes.length
  /-- The hash type of the signature. -/
  kind : readLE s.mem (sp + 84) 4 = method.toBitVec.zeroExtend 64
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start keys sigs recs src cap code cost
    (holdWords c keys sigs src cap code.length i j key sig) s.mem

end BtcLean.Impl.ISA.RV64.Multisig
