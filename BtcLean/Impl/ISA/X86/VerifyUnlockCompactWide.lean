import BtcLean.Impl.ISA.X86.VerifyUnlockCompactReply
import BtcLean.Impl.ISA.X86.VerifyUnlockCompactBytes

/-!
  # The five-byte CompactSize count

  The FE and payload calls each receive an independent scratch memory.
  The second call reads the count in the first reply's preserved RBX.

  Checked claims:
  * The two calls append the marker and then the actual four-byte count
    in the same order as the independent transaction codec.
  * The caller and nested frame give the canonical bytes at both
    sides of 65536 and at the maximum vector and script lengths.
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

/-- The FE arm resumes at offset 187 with both measured writes
combined into the canonical five-byte count. -/
theorem CompactLive.wide (h : CompactLive start s n bytes nested)
    (entry : CompactEntry start n bytes nested) (site : s.pc = coreAMD64WriteCompactSizeBase + 67)
    (obj : s.regs 7 = writerContext) (large : 65536 ≤ n)
    (first second : Memory) :
    ∃ mid out, CompactWrite s mid (coreAMD64WriteCompactSizeBase + 87) bytes [0xfe] first nested ∧
      CompactWrite mid out (coreAMD64WriteCompactSizeBase + 109) (bytes ++ [0xfe])
        (CompactSize.encodeFixedWidth 4 (UInt64.ofNat n)) second nested ∧
      CompactLive start out n (bytes ++ CompactSize.encode (UInt64.ofNat n)) nested := by
  obtain ⟨code, ex⟩ := (entry.images.after h.frame.span (countWritable nested)).1
  obtain ⟨_, call, path, step⟩ :=
    Eval.Compact.marker32 (f := s.flags) (fs := s.fsBase) code ex h.top (obj.trans h.args.2.symm)
      (by cases nested <;> exact writable (by decide) (by decide))
      (by cases nested <;> exact writable (by decide) (by decide)) (by decide)
  rw [← site] at path
  have port := h.prepare (off := 9) (data := [0xfe]) entry.images path step
    (by decide) (by decide) (compactMarker32 _ _ nested)
  have bound := entry.bounds.2
  rw [ite_eq_right (Nat.not_lt_of_le large)] at bound
  obtain ⟨mid, tag, live⟩ := h.write port (by simp only [List.length_cons, List.length_nil]; omega)
    first
  obtain ⟨body, fetch⟩ := (entry.images.after live.frame.span (countWritable nested)).1
  obtain ⟨_, call2, path2, step2⟩ :=
    Eval.Compact.payload32 (f := mid.flags) (fs := mid.fsBase) body fetch live.top
      (by cases nested <;> exact writable (by decide) (by decide))
      (by cases nested <;> exact writable (by decide) (by decide)) (by decide)
  rw [← tag.pc] at path2
  have port2 := live.prepare (off := 12)
    (data := CompactSize.encodeFixedWidth 4 (UInt64.ofNat n)) entry.images path2 step2
    (by decide) (by decide) (by rw [live.args.1]; exact compactPayload32 _ _ _ nested)
  obtain ⟨out, value, done⟩ := live.write port2 (by
    simp only [List.length_append, List.length_cons, List.length_nil,
      CompactSize.encodeFixedWidth_length]
    omega) second
  refine ⟨mid, out, tag, value, ?_⟩
  rw [compactWide large entry.bounds.1, ← List.append_assoc]
  exact done

/-- Both stack locations supply the exact bytes at the FD to FE
transition and at the maximum output count and total script length. -/
theorem compactWideBoundaryBytes (m heap : Memory) (link : Word) (nested : Bool) :
    let sp := countBase nested
    let marker := ShaReply.argument (writeMem m sp (sp + 7) 1 253 link) (sp + 7) 1
    let last := ShaReply.argument
      (writeMem heap sp (sp + 10) 2 (word 65535) link) (sp + 10) 2
    let tag := ShaReply.argument (writeMem m sp (sp + 9) 1 254 link) (sp + 9) 1
    let payload := fun n => ShaReply.argument
      (writeMem heap sp (sp + 12) 4 (word n) link) (sp + 12) 4
    marker ++ last = [253, 255, 255] ∧ tag ++ payload 65536 = [254, 0, 0, 1, 0] ∧
      tag ++ payload 131072 = [254, 0, 0, 2, 0] ∧
      tag ++ payload 1048576 = [254, 0, 0, 16, 0] := by
  dsimp only
  rw [compactMarker m link nested, compactPayload heap link 65535 nested,
    compactMarker32, compactPayload32, compactPayload32, compactPayload32]
  exact ⟨rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
