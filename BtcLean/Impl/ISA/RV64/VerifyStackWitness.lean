import BtcLean.Impl.ISA.RV64.VerifyStackRefusalCall

/-!
  # The signature helper with the original witness installed

  The signing routine reads the transaction from the caller's image. The
  verifier's image also holds the witness of the input. The two images agree
  on every address that the static image covers, so the states are the same.

  Checked claims:
  * Installing the witness leaves every static byte unchanged.
  * The helper's call, its reply and its refusal hold for both images.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open KeyHash (StackRoom ScriptImage)
open Core.Legacy (image caller)

set_option maxRecDepth 65536

variable {m heap : Memory} {c z u w : State} {script signature key : List UInt8} {flags : Flags}
  {p q array : Word} {empty ok : Bool} {tx : Tx} {i : Nat} {coin : Coin}

/-- The caller's memory with the transaction and the input's witness. -/
abbrev witnessed (tx : Tx) (i : Nat) (coin : Coin) (empty : Bool) :
    Core.CallerMemory (BitVec 64) :=
  ⟨Core.SequenceWitness.install (image tx.body i coin) empty⟩

/-- The witness lies outside the static image. -/
theorem scriptImage_install :
    ScriptImage (supplied := ⟨Core.SequenceWitness.install m empty⟩) script heap ↔
      ScriptImage (supplied := ⟨m⟩) script heap := by
  have same (a : Word) (fixed : KeyHash.staticByte a) :
      @VerifySequenceFixture.memory ⟨Core.SequenceWitness.install m empty⟩ script a =
        @VerifySequenceFixture.memory ⟨m⟩ script a := by
    have gap : DisjointRead Core.SequenceWitness.address 24 a 1 := by
      apply Core.SequenceWitness.apart
      unfold KeyHash.staticByte at fixed
      omega
    have same := (Core.SequenceWitness.frame m empty).byte gap (by decide : 0 < 1)
    have byte : Core.SequenceWitness.install m empty a = m a := by simpa [word] using same
    unfold VerifySequenceFixture.memory EngineWitness.Segment.loadWith
    simp only [byte]
  exact ⟨fun h a fixed => (h a fixed).trans (same a fixed),
    fun h a fixed => (h a fixed).trans (same a fixed).symm⟩

variable [room : StackRoom (BitVec 64)]

/-- The helper's call is the same with the bare transaction image. -/
theorem AtCheckSig.bare
    (h : AtCheckSig (supplied := witnessed tx i coin empty) script signature key p q array flags
      z u) :
    AtCheckSig (supplied := caller tx i coin) script signature key p q array flags z u := by
  obtain ⟨path, ⟨size, args, loaded, store, guard, space⟩, link, mem, loop, inverse, result⟩ := h
  let _ : Core.CallerMemory (BitVec 64) := caller tx i coin
  exact ⟨path, ⟨size, args, scriptImage_install.mp loaded, store, guard, space⟩, link, mem, loop,
    inverse, result⟩

omit room in
/-- The reply is the same with the witness installed. -/
theorem Reply.installed (h : Reply (supplied := caller tx i coin) script ok c w) :
    Reply (supplied := witnessed tx i coin empty) script ok c w := by
  obtain ⟨pc, success, byte, loop, inverse, reads, loaded⟩ := h
  let _ : Core.CallerMemory (BitVec 64) := witnessed tx i coin empty
  exact { pc, success, byte, loop, inverse, reads, image := scriptImage_install.mpr loaded }

omit room in
/-- The refusal is the same with the witness installed. -/
theorem Refusal.installed (h : Refusal (supplied := caller tx i coin) script c w) :
    Refusal (supplied := witnessed tx i coin empty) script c w := by
  obtain ⟨pc, failed, loop, reads, status, loaded⟩ := h
  let _ : Core.CallerMemory (BitVec 64) := witnessed tx i coin empty
  exact { pc, failed, loop, reads, status, image := scriptImage_install.mpr loaded }

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
