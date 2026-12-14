import BtcLean.Impl.ISA.RV64.VerifyKeyHashFinalizeLink
import BtcLean.Impl.ISA.Core.ShaFinalize

/-!
  # RV64 Core crypto call frames

  A primitive can use the mapped lower stack and clobber
  volatile registers. It returns through its incoming link.
  The caller handles the effect on each receiver separately.

  Checked claims:
  * Scratch misses the interpreter frame.
  * The interpreter and all six helper images stay loaded.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (live regs)
open Verify (LoadedText)

/-- The reserved callee space ends exactly at the interpreter SP. -/
def scratchSize : Nat := (child sp).toNat - 0x7000

/-- Both permissions cover every byte below the call and the
scratch range ends exactly at the incoming stack pointer. -/
theorem scratchAccess :
    Span permissions.readable 0x7000 scratchSize ∧
    Span permissions.writable 0x7000 scratchSize ∧
    0x7000 + word scratchSize = child sp ∧ (child sp).toNat % 16 = 0 :=
  ⟨readable (by decide), writable (by decide) (by decide), rfl, by decide⟩

/-- A primitive can leave arbitrary bytes throughout the callee stack. -/
def scratchEffect (scratch m : Memory) : Memory :=
  fun a => if (a - 0x7000).toNat < scratchSize then scratch a else m a

/-- Scratch changes no read disjoint from the callee stack. -/
theorem scratchFrame (scratch m : Memory) :
    Scan.Framed m (scratchEffect scratch m) 0x7000 scratchSize := by
  intro a n gap
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => gap j (by omega))]
    unfold scratchEffect
    rw [ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

/-- Model the integer ABI with a poisoned value for volatile registers
other than the method's return register. -/
def returned (s : State) (value : Word) (scratch out : Memory) : State :=
  ⟨s.regs 1, fun j =>
    if j = 10 then value
    else if j ∈ [0, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] then s.regs j
    else 0xdead, scratchEffect scratch out⟩

/-- The model restores the received PC and the platform and saved
integer registers, including the caller's stack pointer. -/
theorem returned_abi (s : State) (value : Word) (scratch out : Memory) :
    (returned s value scratch out).pc = s.regs 1 ∧
    ∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] →
      (returned s value scratch out).regs j = s.regs j := by
  refine ⟨rfl, fun j hj => ?_⟩
  have ne : j ≠ 10 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  exact (ite_eq_right ne).trans (ite_eq_left (List.mem_cons_of_mem 0 hj))

variable {out : Memory} {addr : Word} {code : Array (BitVec 8)}

/-- A write below the saved registers misses all executable text. -/
theorem framedText (frame : Scan.Framed m out 0x7000 3224)
    (mapped : Text.Mapped addr code m) (ex : TextAccess permissions addr code.size) :
    Text.Mapped addr code out := by
  refine frame.mapped ?_ mapped
  have localSpan : Span permissions.writable 0x7000 3224 := writable (by decide) (by decide)
  intro i hi
  by_contra! within
  have same := localSpan.2 _ within
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (0x7000 : Word),
    BitVec.sub_add_cancel] at same
  exact permissions.protectedCode _ (ex.2.2 i hi) same

/-- Callee and temporary writes retain all six crypto images. -/
theorem HashText.framed (before : HashText m) (frame : Scan.Framed m out 0x7000 3224) :
    HashText out := by
  have same {a image} (part : LoadedText permissions live m sp (regs 15) a image) :
      LoadedText permissions live out sp (regs 15) a image :=
    ⟨framedText frame part.1 part.2.1, part.2⟩
  exact ⟨same before.ripemd160Ctor, same before.ripemd160Write, same before.ripemd160Finalize,
    same before.sha256Ctor, same before.sha256Write, same before.sha256Finalize⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
