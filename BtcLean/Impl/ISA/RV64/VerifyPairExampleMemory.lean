import BtcLean.Impl.ISA.RV64.VerifyWitnessMemory
import BtcLean.Impl.ISA.RV64.VerifyPairSpend
import BtcLean.Impl.ISA.Spend.PushExample

/-!
  # RV64 Core memory for the two-push example

  The locking prevector contains the five shared script bytes.
  The image layout follows the OP_1 example, with the same empty
  scriptSig, guard words, caller stack and clear flag bits. Both
  payloads have length one and require no memmove binding.

  Checked claims:
  * The segments are ordered, with the exact reader and verifier images.
  * The initialized witness guard, canary and nonnull status slot are available.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

/-- The caller returns to the replay link at 0x6200. -/
def regs (i : Nat) : Word := if i = 1 then 0x6200 else VerifyWitness.regs i

/-- The old verifier and interpreter images serve both examples. -/
def parts : List Segment :=
  [.field 0x201c 0,
   .image 0x3000 (PushExample.bytes.map UInt8.toBitVec).toArray,
   .field 0x301c (BitVec.ofNat 64 PushExample.bytes.length)] ++ VerifyWitness.parts.drop 3

/-- No listed image overlaps another segment or wraps the address space. -/
theorem ordered : Segment.ordered 0 parts = true := by decide +kernel

/-- The caller installs the listed segments and no other data. -/
def memory : Memory := Segment.load parts

/-- The three heap intervals are outside the caller's protected storage. -/
def live (x : Word) : Prop :=
  x.toNat < 0x5000 ∨ (0x6000 ≤ x.toNat ∧ x.toNat < 0x9400) ∨
    (0x9800 ≤ x.toNat ∧ x.toNat < 0x1000000)

/-- The guest may write the status, stack and heap regions.
The last interval has room for every reader request below 2^31 bytes. -/
def permissions : Permissions where
  executable x := 0x60000 ≤ x.toNat ∧ x.toNat < 0x900000
  readable x := x.toNat < 0x81000000
  writable x := (0x4000 ≤ x.toNat ∧ x.toNat < 0x4004) ∨
    (0x7000 ≤ x.toNat ∧ x.toNat < 0x8000) ∨ (0x5000 ≤ x.toNat ∧ x.toNat < 0x6000) ∨
    (0x9400 ≤ x.toNat ∧ x.toNat < 0x9800) ∨ (0x1000000 ≤ x.toNat ∧ x.toNat < 0x81000000)
  protectedCode := by intro x text write; omega

variable {a : Word} {n : Nat} {code : Array (BitVec 8)}

/-- The caller protects all intervals outside the heap below the loader limit. -/
theorem kept (ok : a.toNat + n ≤ 0x5000 ∨
    (0x6000 ≤ a.toNat ∧ a.toNat + n ≤ 0x9400) ∨
    (0x9800 ≤ a.toNat ∧ a.toNat + n ≤ 0x1000000)) : Span live a n := by
  apply interval (by omega)
  intro x lo hi
  unfold live
  omega

/-- All memory below the end of the reader pool is readable. -/
theorem readable (fit : a.toNat + n ≤ 0x81000000) : Span permissions.readable a n :=
  interval (by omega) fun _ _ hi => hi.trans_le fit

/-- The call stack admits local stores, including the nested reader frame. -/
theorem writable (lo : 0x7000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x8000) :
    Span permissions.writable a n :=
  interval (by omega) fun _ start stop => .inr (.inl ⟨lo.trans start, stop.trans_le hi⟩)

/-- The preceding writes miss ranges outside the stack and status word. -/
theorem outside (ok : a.toNat + n ≤ 2 ^ 64 ∧
    (a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat) ∧
    (a.toNat + n ≤ 0x4000 ∨ 0x4004 ≤ a.toNat)) : Outside sp (regs 15) a n :=
  VerifyWitness.outside ok

/-- Aligned data reads below the fixture bound are permitted. -/
theorem access (ok : a.toNat % n = 0 ∧ a.toNat + n ≤ 0x81000000) :
    DataAccess permissions.readable a n :=
  ⟨ok.1, readable ok.2⟩

/-- Halfword-aligned instructions in the linked text region may execute. -/
theorem executable (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + n ≤ 0x900000) :
    TextAccess permissions a n :=
  ⟨ok.1, interval (by omega) fun _ lo hi => ⟨ok.2.1.trans lo, hi.trans_le ok.2.2⟩⟩

/-- Each listed text image in the code interval is executable, protected
and disjoint from the verifier's writes. -/
theorem text (i : Nat) (idx : parts[i]? = some (.image a code))
    (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x900000) :
    LoadedText permissions live memory sp (regs 15) a code :=
  ⟨Segment.mapped ordered idx, executable ok, outside (by omega), kept (by omega)⟩

/-- The verifier has a mapped stub and a resolved target at the stated slot. -/
theorem loaded : Loaded permissions memory 0 sp (regs 15) fill := by
  obtain ⟨verify, ex, safe, _⟩ := text (a := coreRV64VerifyScriptBase)
    (code := coreRV64VerifyScript) 12 rfl (by decide +kernel)
  obtain ⟨stub, exec, apart, _⟩ := text (a := coreRV64MemsetPLTBase)
    (code := coreRV64MemsetPLT) 7 rfl (by decide +kernel)
  exact ⟨verify, ex, safe, stub, exec, apart, access (by decide),
    Segment.readField (i := 23) ordered rfl, outside (by decide), by decide⟩

/-- The aligned verifier and interpreter frames lie inside the supplied stack. -/
theorem frames : Frames permissions sp :=
  ⟨readable (by decide), writable (by decide) (by decide), by decide,
    readable (by decide), writable (by decide) (by decide)⟩

/-- Every listed guard byte is one. -/
theorem initialized (i : Nat) (idx : parts[i]? = some (.image a #[1])) :
    readLE memory a 1 ≠ 0 := by
  have first := Segment.mapped ordered idx 0 (by decide)
  rw [BitVec.add_zero] at first
  rw [readByte, show memory a = 1 from first]
  decide

/-- The static empty witness has already been initialized. -/
theorem ready : WitnessReady permissions memory 0 sp :=
  ⟨access (by decide), initialized 29 rfl, away (by decide)⟩

/-- The linked cell points to the caller's canary. -/
theorem cell : readLE memory (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 :=
  Segment.readField (i := 24) ordered rfl

/-- Every helper sees the same initial canary. -/
theorem canary : readLE memory 0x6028 8 = 0xc0ffee := Segment.readField (i := 4) ordered rfl

/-- The status pointer initially points at a nonzero sentinel. -/
theorem sentinel : readLE memory (regs 15) 4 = 0xffffffff := by decide +kernel

end BtcLean.Impl.ISA.RV64.VerifyPairExample
