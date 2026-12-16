import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagTransmit

/-!
  # The x86-64 serializer callback returns to the double-hash driver

  Checked claims:
  * The binary writer and captured callback return success through the actual two links.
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

variable {sp : Word} {origin : Memory}

/-- The serializer has returned to the double-hash driver.
The complete stream and the two saved result pointers are live. -/
structure MessageReady (origin : Memory) (message : List UInt8) (v : State) : Prop where
  /-- The original receiver now contains the full preimage. -/
  data : ReleaseData origin v.mem message
  /-- The driver and the signing caller retain the measured slots. -/
  upper : CallbackSlots v.mem
  /-- The serializer returned to the actual indirect-call link. -/
  pc : v.pc = btcdAMD64DoubleHashRawBase + 165
  /-- The driver's registers are restored. -/
  caller : v.regs 4 = driverSP + 8 ∧ v.regs 5 = driverSP + 104 ∧
    v.regs 14 = 0x6000 ∧ v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- Both nil words arrive in the driver. -/
  nil : v.regs 0 = 0 ∧ v.regs 3 = 0

/-- The writer pops its actual +118 address. Its nil error selects
the checked callback epilogue, which returns to the +165 driver link. -/
theorem TagWritten.exit (space : TxCopy.Buffers permissions body)
    (writer : TagWritten origin prior u) :
    let access := hashAccess space.outputs.grant
    ∃ s v, Returns access u (· = s) ∧ Returns access s (· = v) ∧
      MessageReady origin prior v ∧ v.fsBase = u.fsBase := by
  obtain ⟨sp, gor, low, high⟩ := writer.caller
  have prev := wirePrior space
  have img := wireLoaded space writer.data.pool.binaryWrite
  obtain ⟨a, s, path, fetch, step, pc, top, _, thread, fs, lo, hi, mem, ax, _⟩ :=
    wireTagDone (p := hashAccess space.outputs.grant) (r := u.regs)
      (f := u.flags) (fs := u.fsBase) (btcdAMD64CalcSignatureHashFuncBase + 118)
      img.1 img.2.1 (cloneRead prev (by decide)) sp writer.saved.2 (by decide)
  rw [← writer.pc] at path
  have ready : ReleaseData origin s.mem prior := mem.symm ▸ writer.data
  have cb := SigningSerial.callback ready.ready.linked
  have upper : CallbackSlots s.mem := mem.symm ▸ writer.upper
  obtain ⟨b, v, back, fetch', step', addr, stack, bp, g, seg, l, h, eq, nil, err⟩ :=
    wireTagReturn (p := hashAccess space.outputs.grant) (sp := encodeSP + 8) (r := s.regs)
      (f := s.flags) (fs := s.fsBase) (btcdAMD64DoubleHashRawBase + 165)
      cb.1 (cb.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩)
      (cloneRead prev (by decide)) top (ax.trans writer.nil.1) upper.2.1 (by decide)
  rw [← pc] at back
  exact ⟨s, v, ⟨a, s, path, fetch, step, rfl⟩,
    ⟨b, v, back, fetch', step', rfl⟩, ⟨eq.symm ▸ ready, eq.symm ▸ upper, addr,
      ⟨stack, bp.trans upper.1, g.trans (thread.trans gor), l.trans (lo.trans low),
        h.trans (hi.trans high)⟩, nil, err⟩, seg.trans fs⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
