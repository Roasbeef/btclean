import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireAmountSave

/-!
  # The active RV64 output amount in memory

  Checked claims:
  * The amount comes from the original granted row.
  * The receiver and cursor remain live after the exact eight stores.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The writer has reached its interface lookup with precisely the
current output amount in the entire scratch slice. -/
structure AmountFilled (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (t : State) : Prop where
  /-- The cursor, prefix and current output remain live. -/
  live : OutputLive baseMem tx i h sig method ptr n prior t.mem
  /-- The writer is about to read its method pointer. -/
  pc : t.pc = btcdRV64WriteTxOutBufBase + 152
  /-- The current stack and goroutine identify the same writer. -/
  caller : t.regs 2 = wireOutputSP ∧ t.regs 27 = 0x6000
  /-- The original table and SHA receiver are unchanged. -/
  writer : t.regs 10 = writerPtr ∧ t.regs 11 = hashPtr
  /-- The whole scratch buffer will be passed to the writer. -/
  slice : t.regs 15 = buffer ∧ t.regs 16 = 8 ∧ t.regs 17 = 8
  /-- The actual eight bytes recover the effective amount. -/
  value : readLE t.mem buffer 8 = live.held.item.value.toBitVec

/-- The granted row and prior stack pass the caller checks. The
eight stores fill the scratch space in little-endian order. -/
theorem OutputStarted.fill (v : OutputStarted baseMem tx i h sig method ptr n prior t) :
    ∃ u, CheckedTrace v.held.ctx.space.outputs.grant t u ∧
      AmountFilled baseMem tx i h sig method ptr n prior u := by
  obtain ⟨s, path, live, pc, sp, g, tab, obj, row, buf, len, cap⟩ := v.save
  have img := SigningSerial.outputMethod live.ready.linked
  have access := CloneOutput.prior v.held.ctx.space
  obtain ⟨a, store, loc, stack, thread, table, rcvr, addr, width, room, mem⟩ :=
    outputAmount (p := v.held.ctx.space.outputs.grant) (r := s.regs) img.1 img.2.1
      (by rw [buf]; exact separate (by decide) (by decide +kernel) (by decide))
      (by rw [buf]; exact live.ready.fresh.2.1.mono access.2.2)
      (by rw [buf]; exact live.ready.fresh.2.2.1)
      (by rw [row]; exact ⟨live.held.row.2.2.2, by
        simpa using live.held.row.1.field 0 8 (by decide)⟩)
  rw [← pc] at store
  rw [row, buf] at mem
  have after := live.buffered (heap := a.mem) (mem.symm ▸ amountBytes_frame _ _)
  refine ⟨a, path.trans store, after, loc, ⟨stack.trans sp, thread.trans g⟩,
    ⟨table.trans tab, rcvr.trans obj⟩, ⟨addr.trans buf, width.trans len, room.trans cap⟩, ?_⟩
  change readLE a.mem buffer 8 = live.held.item.value.toBitVec
  rw [mem, amountBytes_read]
  exact (live.held.ctx.outputIndexed live.held.active).fields.1

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
