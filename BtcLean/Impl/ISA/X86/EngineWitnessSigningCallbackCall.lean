import BtcLean.Impl.ISA.X86.EngineWitnessSigningTableState
import BtcLean.Impl.ISA.X86.ExecuteSigningCallback

/-!
  # The live hash callback invocation

  Checked claims:
  * The linked closure pointer and dynamic interface arrive at the
    checked callback target with the driver's continuation on the stack.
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


/-- The callback receives the interface in AX and BX and its
closure in DX, read from the actual saved driver argument. -/
structure CallbackCall (x e c : State) : Prop where
  /-- The checked call starts at the type assertion continuation. -/
  trace : CheckedTrace (hashAccess permissions) e c
  /-- Execution reaches the linked signing callback. -/
  pc : c.pc = btcdAMD64CalcSignatureHashFuncBase
  /-- The callback receives the original closure. -/
  closure : c.regs 2 = x.regs 0
  /-- The interface comprises the returned table and the same fresh digest. -/
  args : c.regs 0 = writerPtr ∧ c.regs 3 = hashPtr
  /-- The actual stack, frame pointer, thread and zero vector survive. -/
  caller : c.regs 4 = driverSP ∧ c.regs 5 = driverSP + 104 ∧ c.regs 14 = 0x6000 ∧
    c.fsBase = x.fsBase ∧ c.regs 46 = 0 ∧ c.regs 47 = 0
  /-- The sole write is the actual +165 continuation. -/
  mem : c.mem = storeLE 8 e.mem driverSP (btcdAMD64DoubleHashRawBase + 165)

/-- The admitted response supplies the actual interface. The
original saved argument supplies the code address read by CALL. -/
theorem WriterGrant.callback (writer : SigningWriter tx i hash sig method w g x)
    (grant : WriterGrant scratch d e) (state : TableState x e) :
    ∃ c, CallbackCall x e c := by
  have img := SigningSerial.driver state.linked
  have code : readLE e.mem (x.regs 0) 8 = btcdAMD64CalcSignatureHashFuncBase := by
    have pc := writer.capture.1
    rw [writer.call.arg] at pc ⊢
    rw [state.frame.read (by decide) (by decide) (by decide), pc]
  have read : UserSpan permissions.readable (x.regs 0) 8 := by
    rw [writer.call.arg]
    exact readable (by decide)
  obtain ⟨top, base, thread, seg, lo, hi⟩ := state.caller
  obtain ⟨_, c, path, pc, sp, bp, gor, fs, l, h, table, dx, obj, mem⟩ :=
    driverCallback (f := e.flags) (fs := e.fsBase) img.1 img.2.1 (readable (by decide))
      (grant.writable.field (shaScratch driverSP) 8 (by decide)) read top state.args.1 code
  rw [← grant.pc] at path
  exact ⟨c, hashAccess_trace path, pc, dx,
    ⟨table.trans grant.result, obj.trans state.args.2⟩,
    ⟨sp, bp.trans base, gor.trans thread, fs.trans seg, l.trans lo, h.trans hi⟩, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
