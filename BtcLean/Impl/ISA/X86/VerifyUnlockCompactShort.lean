import BtcLean.Impl.ISA.X86.VerifyUnlockCompactReply
import BtcLean.Impl.ISA.X86.VerifyUnlockCompactBytes

/-!
  # The short CompactSize count

  The single-byte case bypasses both marker and payload. Its actual
  nested writer reads exactly the low byte of the supplied count.

  Checked claims:
  * Below 253 the checked writer resumes with the full CompactSize
    encoding appended to the previous SHA prefix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {nested : Bool}

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

open BtcLean.Serialize

/-- The one-byte case reaches the continuation at offset 212 after
one write whose argument is the complete count encoding. -/
theorem CompactLive.direct (h : CompactLive start s n bytes nested)
    (entry : CompactEntry start n bytes nested) (site : s.pc = coreAMD64WriteCompactSizeBase + 192)
    (count : s.regs 6 = word n) (obj : s.regs 7 = writerContext)
    (short : n < 253) (scratch : Memory) :
    ∃ out, CompactWrite s out (coreAMD64WriteCompactSizeBase + 212) bytes
      (CompactSize.encode (UInt64.ofNat n)) scratch nested ∧
      CompactLive start out n (bytes ++ CompactSize.encode (UInt64.ofNat n)) nested := by
  obtain ⟨code, ex⟩ := (entry.images.after h.frame.span (countWritable nested)).1
  obtain ⟨_, call, path, step⟩ :=
    Eval.Compact.short (f := s.flags) (fs := s.fsBase) code ex h.top (obj.trans h.args.2.symm)
      (by cases nested <;> exact writable (by decide) (by decide))
      (by cases nested <;> exact writable (by decide) (by decide)) (by decide)
  rw [← site] at path
  have port := h.prepare (off := 6) (data := CompactSize.encode (UInt64.ofNat n))
    entry.images path step (by decide) (by decide)
    (by rw [count]; exact compactDirect _ _ short nested)
  refine h.write port ?_ scratch
  have len : (CompactSize.encode (UInt64.ofNat n)).length = 1 := by
    rw [← compactDirect s.mem 0 short]
    rfl
  have bound := entry.bounds.2
  split at bound <;> omega

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
