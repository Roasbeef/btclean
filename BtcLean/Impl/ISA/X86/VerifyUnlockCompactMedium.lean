import BtcLean.Impl.ISA.X86.VerifyUnlockCompactReply
import BtcLean.Impl.ISA.X86.VerifyUnlockCompactBytes

/-!
  # The three-byte CompactSize count

  The FD and payload calls each receive an independent scratch memory.
  The second call reads the count in the first reply's preserved RBX.

  Checked claims:
  * The two calls append the marker and then the actual two-byte count
    in the same order as the independent transaction codec.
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

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

open BtcLean.Serialize

/-- The FD arm resumes at offset 187 with both measured writes
combined into the canonical three-byte count. -/
theorem CompactLive.medium (h : CompactLive start s n bytes)
    (entry : CompactEntry start n bytes) (site : s.pc = coreAMD64WriteCompactSizeBase + 144)
    (obj : s.regs 7 = writerContext) (large : 253 ≤ n) (first second : Memory) :
    ∃ mid out, CompactWrite s mid (coreAMD64WriteCompactSizeBase + 164) bytes [0xfd] first ∧
      CompactWrite mid out (coreAMD64WriteCompactSizeBase + 187) (bytes ++ [0xfd])
        (CompactSize.encodeFixedWidth 2 (UInt64.ofNat n)) second ∧
      CompactLive start out n (bytes ++ CompactSize.encode (UInt64.ofNat n)) := by
  obtain ⟨code, ex⟩ := (entry.images.after h.frame.span).1
  obtain ⟨_, call, path, step⟩ :=
    Eval.Compact.marker (f := s.flags) (fs := s.fsBase) code ex h.top (obj.trans h.args.2.symm)
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← site] at path
  have port := h.prepare (off := 7) (data := [0xfd]) entry.images path step
    (by decide) (by decide) (compactMarker _ _)
  obtain ⟨small, bound⟩ := entry.bounds
  obtain ⟨mid, tag, live⟩ := h.write port (by simp only [List.length_cons, List.length_nil]; omega)
    first
  obtain ⟨body, fetch⟩ := (entry.images.after live.frame.span).1
  obtain ⟨_, call2, path2, step2⟩ :=
    Eval.Compact.payload (f := mid.flags) (fs := mid.fsBase) body fetch live.top
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← tag.pc] at path2
  have port2 := live.prepare (off := 10)
    (data := CompactSize.encodeFixedWidth 2 (UInt64.ofNat n)) entry.images path2 step2
    (by decide) (by decide) (by rw [live.args.1]; exact compactPayload _ _ _)
  obtain ⟨out, value, done⟩ := live.write port2 (by
    simp only [List.length_append, List.length_cons, List.length_nil,
      CompactSize.encodeFixedWidth_length]
    omega) second
  refine ⟨mid, out, tag, value, ?_⟩
  rw [compactMedium large (by omega), ← List.append_assoc]
  exact done

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
