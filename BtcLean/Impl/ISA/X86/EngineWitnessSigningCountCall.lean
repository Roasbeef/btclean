import BtcLean.Impl.ISA.X86.EngineWitnessSigningCountSkip

/-!
  # The base body reaches the input-count writer

  Checked claims:
  * The count and writer registers are loaded from the
    resumed caller after the four-byte version write.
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


/-- The body obtains the current count and pushes its next checked
link with the real writer and slice registers. -/
structure InputCountCall (n : Nat) (q t d : State) : Prop where
  /-- The same state that received the version reply enters the count encoder. -/
  trace : CheckedTrace (hashAccess permissions) t d
  /-- The actual target is WriteVarIntBuf. -/
  pc : d.pc = btcdAMD64WriteVarIntBufBase
  /-- The checked caller retains BP, the thread and the zero pair. -/
  caller : d.regs 4 = versionSP ∧ d.regs 5 = bodySP + 112 ∧ d.regs 14 = 0x6000 ∧
    d.fsBase = q.fsBase ∧ d.regs 46 = 0 ∧ d.regs 47 = 0
  /-- DI contains the current input count, including the singleton case. -/
  count : d.regs 7 = word n
  /-- The same interface table and SHA object are the destination. -/
  writer : d.regs 0 = writerPtr ∧ d.regs 3 = hashPtr
  /-- The protocol selector remains zero. -/
  protocol : d.regs 1 = 0
  /-- The slice uses the same eight-byte buffer. -/
  slice : d.regs 6 = buffer ∧ d.regs 8 = 8 ∧ d.regs 9 = 8
  /-- Only the marker and the pushed link change. -/
  mem : d.mem = storeLE 8 (noWitness t.mem) versionSP (btcdAMD64TxEncodeBodyBase + 325)

/-- The base branch reloads the real count and supplies the writer
interface and scratch arguments at the linked compact-size encoder. -/
theorem VersionWritten.countCall (written : VersionWritten method tx.body.version q t)
    (entry : SerializerAt tx i hash sig method ptr x r q) :
    ∃ d, InputCountCall (inputCount tx.body method) q t d := by
  obtain ⟨u, prior, site, sp, bp, gor, fs, low, high, same⟩ := written.skip (tx := tx)
  have img := SigningSerial.bodyEncoder written.linked
  have write : UserSpan permissions.writable (bodySP + 79) 1 := writable (by decide) (by decide)
  have code := (noWitness_frame t.mem).mapped (missesText write img.2.1) img.1
  obtain ⟨_, _, _, addr, table, obj, proto, _, data, len, cap⟩ := written.saved.noWitness
  rw [← same] at code addr
  obtain ⟨_, d, go, pc, top, base, thread, seg, lo, hi, count, writer, receiver, mode,
      slice, size, space, stored⟩ :=
    serializerInputCount (f := u.flags) (fs := u.fsBase) code img.2.1 (readable (by decide))
      (writable (by decide) (by decide)) (readable (by decide)) sp addr
  rw [← site] at go
  rw [same, noWitness_frame _ _ _ (separate (by decide) (by decide) (by decide)),
    written.inputLength entry] at count
  rw [same] at writer receiver mode slice size space stored
  rw [proto] at mode
  exact ⟨d, hashAccess_trace (prior.trans go), pc,
    ⟨top, base.trans bp, thread.trans gor, seg.trans fs, lo.trans low, hi.trans high⟩,
    count, ⟨writer.trans table, receiver.trans obj⟩, mode,
    ⟨slice.trans data, size.trans len, space.trans cap⟩, stored⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
