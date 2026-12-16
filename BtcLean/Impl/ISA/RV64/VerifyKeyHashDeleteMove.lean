import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteShift

/-!
  # The checked empty suffix move in FindAndDelete

  The reserved 28-byte object can hold the 25-byte locking program. The
  source and destination of every empty move are inside that object.

  Checked claims:
  * The move uses the real stub, preserves the copy cursors and leaves memory intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open VerifySequenceFixture (writable)

/-- The temporary's cursor stays within its local inline object. -/
theorem resultAt_toNat (bound : n ≤ 25) : (resultAt n).toNat = 29912 + n := by
  rw [resultAt, BitVec.toNat_add, show (deleteFrame + 72).toNat = 29912 from rfl,
    word, BitVec.toNat_ofNat]
  omega

/-- The program cursor remains within the caller's inline script. -/
theorem lockAt_toNat (bound : n ≤ 25) : (lockAt n).toNat = 30120 + n := by
  rw [lockAt, BitVec.toNat_add, show (checkFrame + 56).toNat = 30120 from rfl,
    word, BitVec.toNat_ofNat]
  omega

/-- The resolved move preserves the live count, stack base, both
iterators and the end of the next copy interval. -/
theorem CopyRegs.move (h : CopyRegs r q idx len n removed) {a : Nat → Word}
    (keep : ∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → a j = q j) :
    CopyRegs r a idx len n removed := by
  obtain ⟨regs, cur, wide, low, endAt⟩ := h
  refine ⟨regs.keep ?_, (keep 9 (by decide)).trans cur, (keep 18 (by decide)).trans wide,
    (keep 25 (by decide)).trans low, (keep 27 (by decide)).trans endAt⟩
  intro j hj
  apply keep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The insertion always shifts zero old bytes, including when the
result will reach its full 25-byte length. -/
theorem DeleteLoop.move (loop : DeleteLoop hash signature kept data r idx (idx + n) removed s)
    (size : hash.length = 20) (fit : kept.length + n ≤ 25) :
    ∃ t, ZeroMove (coreRV64FindAndDeleteBase + 164) deleteFrame
        (resultAt kept.length) (resultAt (kept.length + n)) s t ∧
      t.pc = coreRV64FindAndDeleteBase + 164 ∧ t.mem = s.mem ∧
      CopyRegs r t.regs idx kept.length n removed := by
  have image := loop.inputs.image
  obtain ⟨a, path, pc, link, regs, dst, src, count, mem⟩ :=
    deleteShift (image.mapped size (imageIndex coreRV64FindAndDeleteBase) rfl
      (by decide +kernel)) (executable .findAndDelete (by decide +kernel))
      loop.regs loop.locals fit
  rw [← loop.pc] at path
  have lo := resultAt_toNat (show kept.length ≤ 25 by omega)
  have hi := resultAt_toNat fit
  obtain ⟨t, call, here, same, frame⟩ :=
    zeroMove ((image.trace path).move size) pc link (by decide) regs.1.1.1 (by decide)
      src dst count (access ⟨Nat.mod_one _, by omega⟩)
      ⟨Nat.mod_one _, writable (by omega) (by omega)⟩
  exact ⟨t, call.prepend path, here, same.trans mem, regs.move frame⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
