import BtcLean.Impl.ISA.RV64.ExecuteSigningResetInitial
import BtcLean.Impl.ISA.RV64.EngineWitnessSigningHashState

/-!
  # The signing digest reaches the linked Reset

  Checked claims:
  * The actual pointer is preserved in the caller and used as receiver.
  * Its variant byte comes from the same allocation.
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

variable {k : State}

/-- The checked call installs the driver link at +100 and keeps the
original digest pointer, live method and its zero selector byte. -/
structure ResetAt (y a : State) : Prop where
  /-- The caller executes from the allocation continuation. -/
  trace : CheckedTrace permissions y a
  /-- The linked method is reached. -/
  pc : a.pc = btcdRV64ShaResetBase
  /-- The actual link names the next driver instruction. -/
  link : a.regs 1 = btcdRV64DoubleHashRawBase + 100
  /-- The stack and goroutine are those of the same driver. -/
  caller : a.regs 2 = driverSP ∧ a.regs 27 = 0x6000
  /-- The fresh digest is the receiver. -/
  ptr : a.regs 10 = hashPtr
  /-- The only store preserves the receiver pointer. -/
  mem : a.mem = storeLE 8 y.mem (driverSP + 96) hashPtr
  /-- The method body is still installed after the store. -/
  code : Text.Mapped btcdRV64ShaResetBase btcdRV64ShaReset a.mem
  /-- The fresh record is untouched. -/
  zero : ∀ j, j < 120 → a.mem (hashPtr + word j) = 0

/-- The checked caller uses the allocated pointer as the receiver. -/
theorem HashGrant.resetAt (grant : HashGrant scratch k y) (state : HashState x y)
    (pc : y.pc = btcdRV64DoubleHashRawBase + 94) :
    ∃ a, ResetAt y a := by
  have img := SigningSerial.driver state.linked
  have jump := state.methods.shaResetTrampoline
  obtain ⟨a, trace, next, link, sp, g, ptr, mem⟩ :=
    enterReset img.1 img.2.1 jump.1 jump.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (separate (by decide) (by decide) (by decide))
      ⟨by decide, writable (by decide) (by decide)⟩ state.caller.1
  rw [← pc] at trace
  rw [grant.ptr] at mem
  refine ⟨a, trace, next, link, ⟨sp, g.trans state.caller.2⟩, ptr.trans grant.ptr, mem, ?_, ?_⟩
  · rw [mem]
    exact state.methods.shaReset.1.afterStore 8 _ (separate (by decide)
      (by decide +kernel) (by decide +kernel))
  have frame : Framed y.mem a.mem (driverSP + 96) 8 :=
    fun addr n gap => by rw [mem, gap.read_store]
  intro j hj
  exact (frame.byte (separate (by decide) (by decide) (by decide)) hj).trans (grant.clear j hj)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
