import BtcLean.Impl.ISA.X86.EngineWitnessSigningCompactArea

/-!
  # The CompactSize SHA request

  Checked claims:
  * The pushed link leaves the exact selected count bytes readable.
  * The measured frame, operands and digest supply every service guard.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The newly pushed link and all count-writer saves miss the actual payload. -/
theorem CompactSend.argument (sent : CompactSend sp n s t)
    (entry : CompactEntry sp link n s) :
    ShaReply.argument t.mem (t.regs 3) (t.regs 1) = CompactSize.encode (UInt64.ofNat n) := by
  let m := compactSaved s.mem (sp + 8) (s.regs 5) writerPtr hashPtr buffer
  have hi := entry.room.2.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have apart : DisjointRead sp 8 buffer 8 :=
    separate (by omega) (by decide) (.inl ((by omega : sp.toNat + 8 ≤ 0x9000).trans (by decide)))
  have frame : Framed (compactBytes m buffer (word n)) t.mem sp 8 := by
    rw [sent.mem, compactPush]
    exact fun _ _ gap => gap.read_store _ _
  rw [sent.args.2.1, sent.args.2.2.1, ← compactArgument m buffer entry.count.2,
    ShaReply.argument, ShaReply.argument]
  apply congrArg List.ofFn
  funext j
  exact congrArg UInt8.ofBitVec (frame.byte apart
    (show j.val < 8 from lt_of_lt_of_le j.isLt ((compactWidth _).trans (by decide))))

/-- The count transmission is admitted by the existing measured SHA
operation. It appends only the slice obtained at this particular call. -/
theorem CompactSend.request (sent : CompactSend sp n s t)
    (entry : CompactEntry sp link n s) (ready : WireWriter t.mem prior)
    (fits : prior.length + 9 < 2 ^ 64) :
    ShaWriteRequest (hashAccess permissions) (compactLink (word n)) prior
      (CompactSize.encode (UInt64.ofNat n)) t := by
  obtain ⟨top, _, g, _⟩ := sent.caller
  obtain ⟨ptr, buf, count, cap⟩ := sent.args
  have lo := entry.room.1
  have hi := entry.room.2.trans (by decide : serializerSP.toNat ≤ 0x9000)
  have bound := compactWidth (word n)
  have off : (sp + 8).toNat = sp.toNat + 8 :=
    BitVec.toNat_add_of_lt (by change sp.toNat + 8 < 2 ^ 64; omega)
  have actual : (t.regs 1).toNat ≤ 8 := by rw [count]; omega
  have source : buffer.toNat + 8 ≤ 0x4070000 := by decide
  have start : 0x9000 ≤ buffer.toNat := by decide
  have small : (0x7000 : Word).toNat + shaScratch sp ≤ 0x9000 := by
    change 0x7000 + (sp.toNat - 0x7000) ≤ _
    omega
  refine ⟨sent.pc.1, ready.methods.shaWrite, ?_, ?_, g, ?_, ?_, ?_, ?_, ?_,
    ?_, ptr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sent.argument entry, ?_⟩
  · rw [top, sent.mem, compactPush, Scan.read_eight]
  · rw [top]; exact readable (by omega)
  · rw [g]; exact ready.guard
  · rw [g]; exact readable (by decide)
  · rw [top]; exact lo
  · rw [top]; omega
  · rw [top]; exact writable (by decide) small
  · rw [top]; exact writable (by omega) (by omega)
  · rw [ptr]; exact readable (by decide)
  · rw [ptr]; exact hashSpace.2.2.1
  · rw [buf]; exact readable (by omega)
  · rw [cap]; exact actual
  · rw [buf]
    exact separate (by decide) (by omega) (.inl (by decide))
  · rw [top, buf]
    exact separate (by omega) (by omega) (.inl (small.trans start))
  · rw [top, buf]
    exact separate (by omega) (by omega) (.inl (by omega))
  · rw [ptr]; exact ready.stream
  have limit := CompactSize.encode_length_le (UInt64.ofNat n)
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
