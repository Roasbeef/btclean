import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDriverFirst

/-!
  # The RV64 digest result at the caller slot

  Checked claims:
  * The second checked transfer copies from SP+64 to SP+112 and reaches the epilogue.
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

/-- The two actual loops use distinct destinations, leaving the
driver at +356 with its link, signing caller and final digest intact. -/
theorem SecondGrant.moved (grant : SecondGrant baseMem scratch prior u v) :
    ∃ t y, CheckedTrace permissions v t ∧ CheckedTrace permissions t y ∧
      y.pc = btcdRV64DoubleHashRawBase + 356 ∧
      (y.regs 2 = driverSP ∧ y.regs 27 = 0x6000) ∧ DriverHeld baseMem y.mem ∧
      Core.Copy.Prefix v.mem t.mem (driverSP + 8) (driverSP + 64) 32 32 ∧
      Core.Copy.Prefix t.mem y.mem (driverSP + 64) (driverSP + 112) 32 32 := by
  obtain ⟨t, first, pos, caller, held, one⟩ := grant.first
  obtain ⟨s, start, pc, sp, gor, src, dst, stop, mem⟩ :=
    driverLast (r := t.regs) held.code.1 held.code.2.1
  rw [← pos] at start
  rw [caller.1] at sp src dst stop
  have loaded := held.code
  rw [← mem] at loaded
  obtain ⟨y, path, endPC, top, thread, copied⟩ := driverCopy
    (s := s) (dst := driverSP + 112) (src := driverSP + 64) loaded.1 loaded.2.1
    (separate (by decide) (by decide +kernel) (by decide +kernel)) 284 (.inr rfl)
    (readable (by decide)) (writable (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) pc stop src dst
  rw [mem] at copied
  exact ⟨t, y, first, start.trans path, endPC,
    ⟨top.trans sp, thread.trans (gor.trans caller.2)⟩,
    held.transfer copied.1 (.inr rfl), one, copied⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
