import BtcLean.Impl.ISA.GoReads
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.Spend.BodyFull
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.GoPush
import BtcLean.Script.Sighash.Common

/-!
  # The hash call of calcSignatureHash on x86-64

  calcSignatureHash passes a closure to DoubleHashRaw. The closure writes the
  edited transaction and the hash type.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend.TxRead (body Spans Full)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script.Sighash BtcLean.Serialize

/-- DoubleHashRaw with the closure of calcSignatureHash returns the double hash
of the transaction and the hash type. The call has `depth` bytes of stack
below its return address and takes at most `fee` from the heap. -/
def Hashes (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop :=
  ∀ (hashType : UInt32) (work : Word) (s : State),
    GoEnter p H depth 48 btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw I start s →
    writerAssert.Cached p H s.mem → Source p H ⟨s.regs 4, depth, 48⟩ s.mem (s.regs 0) 20 →
    readLE s.mem (s.regs 0) 8 = btcdAMD64CalcSignatureHashFuncBase →
    readLE s.mem (s.regs 0 + 8) 8 = work →
    readLE s.mem (s.regs 0 + 16) 4 = hashType.toBitVec.zeroExtend 64 →
    Spans (Reads p H ⟨s.regs 4, depth, 48⟩ s.mem) s.mem work → Full s.mem work →
    (Codec.encode (body s.mem work)).length < 2 ^ 32 → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧
      ShaReply.argument t.mem (s.regs 4 + 8) 32 =
        (digest (Codec.encode (body s.mem work) ++ Codec.encode hashType)).val ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] fee s.mem t.mem) s

end BtcLean.Impl.ISA.X86.Legacy
