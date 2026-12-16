import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWordPort

/-!
  # The x86-64 wire scratch for a 32-bit field

  Checked claims:
  * The checked writer loads and stores exactly the designated word.
  * Only the first four bytes of the scratch slice change.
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

variable {seq : Bool} {field : UInt32}

/-- The little-endian scratch store leaves the earlier records,
caller slots and digest untouched. -/
theorem wireWord_frame (m : Memory) (field : UInt32) :
    Framed m (storeLE 4 m buffer (field.toBitVec.zeroExtend 64)) buffer 8 := by
  intro a k apart
  exact DisjointRead.read_store (fun j hj =>
    Nat.le_trans (by decide : 4 ≤ 8) (apart j hj)) _ _

/-- Storing the field gives exactly its four wire bytes, even when
the high bit of the unsigned field is set. -/
theorem wireWord_bytes (m : Memory) (field : UInt32) :
    ShaReply.argument (storeLE 4 m buffer (field.toBitVec.zeroExtend 64))
      buffer 4 = Codec.encode field := by
  apply SerializerWord.read32
  rw [Btcd.RiscV.readLE_store32]
  simp

/-- The reached nil check permits the store using the measured
row, index or sequence, and allocated eight-byte buffer. -/
theorem WireWordPort.fill {row : Word} (port : WireWordPort body seq field prior row s) :
    ∃ t, CheckedTrace port.space.outputs.grant s t ∧
      t.pc = wireWordBase seq + (if seq then 169 else 97) ∧
      t.regs 4 = wireWordSP seq ∧ t.regs 14 = 0x6000 ∧ t.fsBase = s.fsBase ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 3 = buffer ∧ t.regs 7 = 8 ∧
      t.mem = storeLE 4 s.mem buffer (field.toBitVec.zeroExtend 64) := by
  have img := SigningSerial.wordMethod port.ready.linked seq
  have before := CloneOutput.prior port.space
  obtain ⟨_, _, src, data, cap⟩ := port.saved
  obtain ⟨top, gor, lo, hi⟩ := port.caller
  obtain ⟨_, t, trace, pc, sp, _, g, fs, low, high, dst, room, mem⟩ :=
    wireWordRead (p := port.space.outputs.grant) (r := s.regs) (f := s.flags)
      (fs := s.fsBase) seq img.1 img.2.1 (cloneRead before (by cases seq <;> decide))
      port.access (versionWritable.mono (fun a h => ⟨h.1, before.2.2 a h.2⟩))
      top port.ok cap src data port.value
  rw [← port.pc] at trace
  exact ⟨t, trace, pc, sp, g.trans gor, fs, low.trans lo, high.trans hi, dst, room, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
