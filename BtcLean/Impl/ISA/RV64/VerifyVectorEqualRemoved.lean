import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualRemoved
import BtcLean.Impl.ISA.RV64.VerifyVectorCompared

/-!
  # Releasing both comparison operands

  Checked claims:
  * The measured interpreter builds the two delete requests at their original header addresses.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {r : Nat → Word}
variable {hash signature key : List UInt8} {ptr address array : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s a b : State}
open BtcLean.Impl.ISA.SpendImages
open Core.StackItems (prior)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Each comparison outcome follows the same two checked release
paths on the commitment and the digest that were compared. -/
theorem VectorCompared.remove {ctx : LoopFrame}
    (seen : VectorCompared hash signature key ptr address array s ctx)
    (size : hash.length = 20) : ∃ t, PairRemoved array s t := by
  obtain ⟨pc, _, start, stop, _, _, _, state⟩ := seen
  obtain ⟨_, dst, _, regs⟩ := state.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  have slots := state.store.contents.2.2
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have gap : DisjointRead (sp + 64) 8 array 96 :=
    (slots.apart (prior _ (ctx.span (by decide)))).flip
  obtain ⟨digest, literal⟩ := state.pair size
  obtain ⟨image, ex⟩ := state.image.interpreter size
  obtain ⟨a, firstPath, site, link, arg, len, bit, saved, mem⟩ :=
    popCommitment image ex head start stop slots.1.2.1 align gap literal
  rw [← pc] at firstPath
  have first := state.image.deleteAt (length := 20) size firstPath site link (by decide)
    ((saved.1 2 (by decide)).trans top) arg (by decide) len
  have loaded := firstPath.mapped image ex.2
  rw [mem] at loaded
  obtain ⟨b, path, target, ret, buf, count, prior, keep, effect⟩ :=
    popDigest (r := a.regs) loaded ex ((saved.1 9 (by decide)).trans head)
      state.store.header.1 slots.1.2.1 align gap digest
  rw [← link, ← mem] at path
  have second := (first.image state.image).deleteAt (length := 20) size path target ret
    (by decide) ((keep.1 2 (by decide)).trans ((saved.1 2 (by decide)).trans top))
    buf (by decide) count
  exact ⟨⟨b.regs 1, b.regs, b.mem⟩, ⟨_, first, second⟩, ret, prior.trans bit,
    saved.trans keep, effect⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
