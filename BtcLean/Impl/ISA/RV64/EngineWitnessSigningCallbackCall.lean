import BtcLean.Impl.ISA.RV64.EngineWitnessSigningTableState
import BtcLean.Impl.ISA.RV64.ExecuteSigningCallback

/-!
  # The reached RV64 signing closure

  Checked claims:
  * The table return uses the actual callback and digest pointer.
  * The indirect call leaves every byte and both outer links intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- At the checked closure call the first two arguments are the actual
writer and digest, and x26 holds the original closure. -/
structure CallbackCall (e f : State) : Prop where
  /-- The path starts at the assertion continuation. -/
  path : CheckedTrace permissions e f
  /-- The closure's linked entry is reached. -/
  pc : f.pc = btcdRV64CalcSignatureHashFuncBase
  /-- The driver can resume after the callback. -/
  link : f.regs 1 = btcdRV64DoubleHashRawBase + 176
  /-- The original signing closure is live in x26. -/
  closure : f.regs 26 = signingSP + 208
  /-- The actual table and the initialized receiver reach the callback. -/
  args : f.regs 10 = writerPtr ∧ f.regs 11 = hashPtr
  /-- Stack and goroutine registers stay live. -/
  caller : f.regs 2 = driverSP ∧ f.regs 27 = 0x6000
  /-- The call reads the arguments without modifying memory. -/
  mem : f.mem = e.mem

/-- The actual table reply takes the indirect call through the original
function pointer. Its arguments are the returned table and saved digest. -/
theorem TableState.invoke (state : TableState x e) (grant : TableGrant scratch d e)
    (writer : SigningWriter tx i h sig method a b x) : ∃ f, CallbackCall e f := by
  have installed := SigningSerial.driver state.linked
  have image : readLE e.mem (signingSP + 208) 8 = btcdRV64CalcSignatureHashFuncBase := by
    rw [state.frame _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), ← writer.call.arg]
    exact writer.capture.1
  obtain ⟨f, trace, pc, link, arg, table, ptr, top, gor, mem⟩ :=
    driverCallback (r := e.regs) installed.1 installed.2.1
      ⟨by decide, readable (by decide)⟩ ⟨by decide, readable (by decide)⟩
      ⟨by decide, readable (by decide)⟩ grant.caller.1 (state.arg.trans writer.call.arg) image
  rw [← grant.pc] at trace
  exact ⟨f, trace, pc, link, arg, ⟨table.trans grant.ptr, ptr.trans state.ptr⟩,
    ⟨top, gor.trans grant.caller.2⟩, mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
