import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireDriverLast

/-!
  # The restored RV64 signing caller reads the full double digest

  Checked claims:
  * The two measured transfers and real return recover the caller slot at SP+8.
  * The actual result of the one-shot service survives both transfers.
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

/-- Complete 32-byte transfer preserves the slice in its original order. -/
theorem digestRead (copy : Core.Copy.Prefix m heap ptr dst 32 32) :
    ShaReply.argument heap dst 32 = ShaReply.argument m ptr 32 := by
  apply congrArg List.ofFn
  funext j
  exact congrArg UInt8.ofBitVec (copy.2 j.val j.isLt)

/-- The driver copies the complete result through its temporary
and returns through the caller's real saved link. -/
structure DriverReturned (baseMem : Memory) (v z : State) : Prop where
  /-- The checked transfer and both write intervals precede the RET. -/
  moves : ∃ t y, CheckedTrace permissions v t ∧ CheckedTrace permissions t y ∧
    Returns permissions y (· = z) ∧ z.mem = y.mem ∧
    Core.Copy.Prefix v.mem t.mem (driverSP + 8) (driverSP + 64) 32 32 ∧
    Core.Copy.Prefix t.mem y.mem (driverSP + 64) (driverSP + 112) 32 32
  /-- The return targets the signing call's continuation. -/
  pc : z.pc = btcdRV64CalcSignatureHashBase + 502
  /-- The restored stack and goroutine belong to the signer. -/
  caller : z.regs 2 = signingSP ∧ z.regs 27 = 0x6000
  /-- The original caller slots and guard remain live. -/
  held : DriverHeld baseMem z.mem
  /-- The caller sees exactly the one-shot output, with no permutation. -/
  data : ShaReply.argument z.mem (z.regs 2 + 8) 32 = ShaReply.argument v.mem (v.regs 2 + 8) 32

/-- The real driver return at +502 preserves the one-shot digest
under all preceding service choices, including private stack use. -/
theorem SecondGrant.returned (grant : SecondGrant baseMem scratch prior u v) :
    ∃ z, DriverReturned baseMem v z := by
  obtain ⟨t, y, first, last, pc, caller, held, one, two⟩ := grant.moved
  obtain ⟨a, z, path, fetch, step, pos, mem, top, gor⟩ :=
    driverExit (r := y.regs) held.code.1 held.code.2.1
      (by rw [caller.1]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [caller.1, held.driver])
  rw [← pc] at path
  have sp : z.regs 2 = signingSP := by rw [top, caller.1]; rfl
  refine ⟨z, ⟨t, y, first, last, ⟨a, z, path, fetch, step, rfl⟩, mem, one, two⟩,
    pos, ⟨sp, gor.trans caller.2⟩, mem.symm ▸ held, ?_⟩
  rw [sp, mem, grant.caller.1]
  exact (digestRead two).trans (digestRead one)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
