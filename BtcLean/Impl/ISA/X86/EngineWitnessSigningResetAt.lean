import BtcLean.Impl.ISA.X86.EngineWitnessSigningResetBytes

/-!
  # The SHA-256 branch at the reached digest

  Checked claims:
  * The same allocated receiver reaches the four constant stores
    through the driver's nested call and Reset's variant test.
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

/-- The non-truncated SHA-256 branch uses the exact allocated record. -/
structure ResetAt (y a : State) : Prop where
  /-- All linked blocks up to the constant stores are checked. -/
  trace : CheckedTrace (hashAccess permissions) y a
  /-- The variant test has selected the SHA-256 arm. -/
  pc : a.pc = btcdAMD64ShaResetBase + 63
  /-- Both stack stores are the ones made by the actual caller. -/
  mem : a.mem = resetStack y.mem driverSP hashPtr
  /-- The same stack, thread and zero vector enter the selected arm. -/
  caller : a.regs 4 = driverSP ∧ a.regs 5 = driverSP + 104 ∧ a.regs 14 = 0x6000 ∧
    a.fsBase = y.fsBase ∧ a.regs 46 = 0 ∧ a.regs 47 = 0
  /-- The receiver is the digest object granted to the driver. -/
  ptr : a.regs 0 = hashPtr

/-- The grant and its actual caller supply the linked branch,
including the byte read at offset 112 from the fresh record. -/
theorem HashGrant.resetAt (grant : HashGrant scratch k y) (state : HashState x y) :
    ∃ a, ResetAt y a := by
  have driver := SigningSerial.driver state.linked
  have write : UserSpan permissions.writable driverSP 160 := writable (by decide) (by decide)
  obtain ⟨sp, bp, thread, _, lo, hi⟩ := state.caller
  obtain ⟨_, t, entry, target, stack, base, gor, fs, l, h, ptr, mem⟩ :=
    enterReset (f := y.flags) (fs := y.fsBase) driver.1 driver.2.1 write sp
  rw [← grant.pc] at entry
  rw [grant.result] at mem ptr
  have img := state.methods.shaReset
  have loaded : Btcd.RiscV.Text.Mapped btcdAMD64ShaResetBase btcdAMD64ShaReset t.mem := by
    rw [mem]
    exact (resetStack_frame _).mapped (separate (by decide) (by decide) (by decide)) img.1
  have read := grant.fresh.1.2.1
  rw [← ptr] at read
  have variant : t.mem (t.regs 0 + 112) = 0 := by
    rw [mem, ptr]
    exact grant.blank 112 (by decide)
  obtain ⟨_, a, test, pc, regs, seg, saved⟩ :=
    resetSHA256 (f := t.flags) (fs := t.fsBase) loaded img.2.1 read variant
  rw [← target] at test
  refine ⟨a, (hashAccess_trace entry).trans test, pc, saved.trans mem, ?_, by rw [regs, ptr]⟩
  rw [regs]
  exact ⟨stack, base.trans bp, gor.trans thread, seg.trans fs, l.trans lo, h.trans hi⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
