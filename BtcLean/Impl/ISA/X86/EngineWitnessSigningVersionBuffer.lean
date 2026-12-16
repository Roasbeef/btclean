import BtcLean.Impl.ISA.X86.EngineWitnessSigningVersionFill

/-!
  # The version store in the live buffer

  Checked claims:
  * The four loaded bytes come from the selected body. The
    store leaves writer dispatch, code and caller intact.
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
open BtcLean.Impl.Btcd.RiscV (readLE_store32)

variable {q r : State}


/-- The allocated eight-byte slice permits a four-byte store. -/
theorem versionWritable : UserSpan permissions.writable buffer 4 := by
  have allocated : UserSpan permissions.writable buffer 8 := scratchSpace.2.2.2.1
  exact allocated.field 0 4 (by decide)

/-- The version store uses the selected transaction's first field. -/
def versionBuffer (m : Memory) (v : UInt32) : Memory :=
  storeLE 4 (versionLocals m) buffer (v.toBitVec.zeroExtend 64)

/-- The measured frame precedes the transaction address. The first
four-byte read therefore yields the original version. -/
theorem SerializerData.version (data : SerializerData tx i hash sig method ptr m) :
    versionWord (versionLocals m) (signingSP + 72) = tx.body.version.toBitVec.zeroExtend 64 := by
  rw [versionWord, versionLocals_frame _ _ _ (separate (by decide) (by decide) (by decide)),
    data.header.version]

/-- The four-byte version store preserves the checked method image. -/
theorem versionBuffer_code (linked : SigningSerial m) (v : UInt32) :
    Btcd.RiscV.Text.Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody (versionBuffer m v) := by
  have img := SigningSerial.bodyEncoder linked
  have write : UserSpan permissions.writable bodySP 184 := writable (by decide) (by decide)
  have prior := (versionLocals_frame _).mapped (missesText write img.2.1) img.1
  exact prior.afterStore 4 _ (missesText versionWritable img.2.1)

/-- The writer method slot stays disjoint from the version store
and every spill in the body. -/
theorem versionBuffer_target (v : UInt32) :
    readLE (versionBuffer m v) (writerPtr + 24) 8 = readLE m (writerPtr + 24) 8 := by
  rw [versionBuffer, DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact versionLocals_frame _ _ _ (separate (by decide) (by decide) (by decide))

/-- The writer's installed scratch slice receives the exact four bytes
of the transaction version, with the writer pair still live. -/
theorem SerializerAt.writeVersion (state : SerializerAt tx i hash sig method ptr x r q) :
    ∃ z, CheckedTrace permissions q z ∧ z.pc = btcdAMD64TxEncodeBodyBase + 119 ∧
      z.regs = put (versionRegs q.regs) 2 (tx.body.version.toBitVec.zeroExtend 64) ∧
      z.fsBase = q.fsBase ∧ z.mem = versionBuffer q.mem tx.body.version := by
  obtain ⟨a, first, site, regs, fs, mem⟩ := state.saveVersion
  have img := SigningSerial.bodyEncoder state.linked
  have write : UserSpan permissions.writable bodySP 184 := writable (by decide) (by decide)
  have mapped := (versionLocals_frame _).mapped (missesText write img.2.1) img.1
  rw [← mem] at mapped
  have receiver : a.regs 0 = signingSP + 72 := by rw [regs]; exact state.call.tx
  have addr : a.regs 8 = buffer := by rw [regs]; exact state.call.slice.1
  obtain ⟨_, z, enter, pc, next, seg, out⟩ := serializerVersionBytes
    (r := a.regs) (f := a.flags) (fs := a.fsBase) mapped img.2.1
    (by rw [receiver]; exact readable (by decide)) (by rw [addr]; exact versionWritable)
  rw [← site] at enter
  rw [receiver, addr, mem, state.data.version] at out
  rw [receiver, mem, state.data.version, regs] at next
  exact ⟨z, first.trans enter, pc, next, seg.trans fs, out⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
