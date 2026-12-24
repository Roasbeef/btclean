import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthStack
import BtcLean.Impl.ISA.RV64.VerifyKeyHashAtPush

/-!
  # Writing a signature to external storage

  The new capacity covers every payload byte and leaves space at its
  end. The original signature and its stack position survive the copy.

  Checked claims:
  * A nonempty signature longer than 27 bytes reaches the builder return.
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
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (reader signatureBuffer)
open VerifySequenceFixture (live kept)
open VerifyWitness (sp)
open Eval.Payload.Sequence (Store)

variable {cap total : Nat} {keep : Word → Prop} {out : Memory}

variable [room : StackRoom (BitVec 64)]

/-- The grown object goes through the same shift, size update,
copy and return as an inline object, with a biased count. -/
def ExternalPayload (r : Nat → Word) (ptr : Word) (width n : Nat) (w back out : State) : Prop :=
  PayloadReady r ptr (signatureBuffer + word width) n w back ∧
  PayloadWritten r ptr (signatureBuffer + word width) (width + 29) n back out

omit room in
/-- The header and payload fit together, with a spare byte left for
the destination argument of the empty suffix move. -/
theorem bufferRoom (long : 27 < signature.length) (bound : signature.length ≤ 520) :
    (Spend.signatureHeader signature).length + signature.length <
      Spend.signatureCapacity (Script.pushEncoding signature).length := by
  have total := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth bound).mpr long)
    (Spend.signatureTotal bound)).2.2
  rwa [Spend.signaturePush bound, List.length_append] at total ⊢

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The real growth return establishes the copy permissions, the
source separation and the guard for the common return instructions. -/
theorem AtGrowth.write {ctx : LoopFrame}
    (h : AtGrowth signature key ptr address array b v w)
    (built : AtBuilder script signature key ptr address array t b ctx)
    (entered : AtInsert signature array b z)
    (head : AtHeader script signature array b y u)
    (branch : AtCapacity signature ptr b u v)
    (size : script.length ≤ 10000) (long : 27 < signature.length)
    (bound : signature.length ≤ 520) :
    ∃ back out, ExternalPayload b.regs ptr (Spend.signatureHeader signature).length
      signature.length w back out := by
  obtain ⟨space, a, trace, mem, args, grown⟩ := h
  have few := (headerWidth bound).2
  have big := (Spend.signatureGrowth bound).mpr long
  have limit := Spend.signatureTotal bound
  have small := (Spend.signatureCapacity_bounds big limit).2.1
  have room := bufferRoom long bound
  have fresh := space.allocate big limit
  have loaded := (head.image.trace branch.trace).trace trace
  obtain ⟨back, ready⟩ := grown.move args loaded size few small fresh room
  have reads := grown.reads (by omega)
  rw [mem, branch.mem] at reads
  have fields := grown.fields few small
  have store := head.reads.store built.store
  have original := payloadInput (reads.store small fresh store) bound
  obtain ⟨saved, guard⟩ := reads.saved small head.saved (head.guard entered)
  have frame := bufferGap small (by decide : builderFrame.toNat + 128 ≤ signatureBuffer.toNat)
  have cell := bufferGap small (by decide : (0x6028 : Word).toNat + 8 ≤ signatureBuffer.toNat)
  obtain ⟨out, written⟩ := ready.write built (ready.call.image (grown.mapped script loaded)) size
    (ready.mem.symm ▸ saved) (by rw [ready.mem]; exact guard)
    (by rw [ready.mem]; exact fields.1) (by omega) original.read
    (fresh.2.1.field _ _ room.le) ((bufferSeparate fresh store).storeField _ _ room.le)
    (frame.storeField _ _ room.le) (cell.storeField _ _ room.le) original.pos bound
  exact ⟨back, out, ready, written⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
