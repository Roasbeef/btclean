import BtcLean.Impl.ISA.X86.EngineCandidateMemory
import BtcLean.Impl.ISA.X86.EngineMalformedReturn

/-!
  # Scanner access to the x86-64 unlocking slice

  The push-only scan uses a different stack frame from the ordinary
  parser. It reads the same script bytes and the opcode number at the
  start of each linked record.

  Checked claims:
  * All scanner reads and frame writes are permitted even for an
    incomplete final push.
  * The full linked scanner image and the opcode fields are available
    in the selected witness caller.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {sp g data cap fs : Word}
  {bytes : List UInt8} {r : Nat → Word} {f : Flags}

/-- An incomplete token read requires the same scanner permissions
as a complete script of the same length. -/
theorem InvalidInput.pushAccess (ctx : InvalidInput p live m sp g data cap bytes)
    (image : ParserImage p live m sp g) (push : PushImage p live m sp)
    (free : StackClearAt true live sp) :
    PushOnly.Access p (Scan.frame sp) g data bytes := by
  have layout := ctx.access.layout
  have sub {a : Word} {n : Nat} (sep : DisjointRead (child sp) 256 a n) :
      Scan.Clear (Scan.frame sp) a n := by
    rw [Scan.Clear, pushBottom]
    simpa using sep.storeField 0 248 (by decide)
  refine ⟨⟨layout.next, ?_, ?_, sub (free _ _ image.next.2.2.1 image.next.2.2.2).clear.2.1,
    ?_, ctx.access.guard, sub ctx.access.guardFrame, ctx.access.barrier, sub ctx.access.flag,
    ctx.access.lookup, push.2⟩, push.1.2.1, sub (free _ _ push.1.2.2.1 push.1.2.2.2).clear.2.1⟩
  · rw [pushBottom]
    simpa using layout.read.field 0 248 (by decide)
  · rw [pushBottom]
    simpa using layout.write.field 0 248 (by decide)
  · rw [pushBottom]
    simpa using ctx.access.tables.field 0 248 (by decide)

end BtcLean.Impl.ISA.X86.NewEngine

namespace BtcLean.Impl.ISA.X86.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer TokenizerImages SpendImages Spend Spend.Malformed NewEngine
open RV64 (Span)
open RV64.EngineWitness (Segment old live high separate interval)

set_option maxRecDepth 65536

private theorem executable {a : Word} {n : Nat}
    (ok : 0x400000 ≤ a.toNat ∧ a.toNat + n ≤ 0x800000) :
    UserSpan permissions.executable a n := by
  refine interval (by omega) ?_
  intro x lo hi
  exact ⟨by omega, ok.1.trans lo, hi.trans_le ok.2⟩

private theorem opcode (op : UInt8) :
    UserSpan permissions.readable (record btcdAMD64OpcodesBase op) 1 := by
  have bound := op.toNat_lt
  have low : op.toBitVec.toNat = op.toNat := rfl
  have atRecord : (record btcdAMD64OpcodesBase op).toNat = 0xfaeb20 + op.toNat * 32 := by
    simp only [record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, low]
    change (0xfaeb20 + (op.toNat % 2 ^ 64 * 32) % 2 ^ 64) % 2 ^ 64 = _
    omega
  apply readable
  rw [atRecord]
  norm_num
  omega

variable {i count n : Nat} {sig pk : List UInt8} {m : Memory}

/-- The installed memory maps the exact push-only routine and permits
fetches from it and reads of the opcode byte in every record. -/
theorem pushImage (caller : WitnessCaller m i count n sig pk images) :
    PushImage permissions live m old :=
  ⟨⟨caller.1.mapped (i := 23) rfl, executable (by decide),
    high (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩, opcode⟩

/-- The push-only scanner can process the selected scriptSig up to the
script size limit, whether or not the last token is complete. -/
theorem pushInput (caller : WitnessCaller m i count n sig pk images)
    (small : sig.length ≤ 10000) (image : ParserImage permissions live m old 0x6000)
    (free : StackClearAt true live old) :
    PushInput permissions live m old 0x6000 0xc000 (word sig.length) sig := by
  have scanner := pushImage caller
  by_cases good : Parses sig
  · have ctx := Split.parsed (data := 0xc000) (by decide) (by decide)
      (SplitFixture.unlockingIn caller.1) good small
    exact ⟨ctx.pushAccess image scanner free, ctx.outside, ctx.backing,
      ctx.contents, by omega, ctx.fits, ctx.limit⟩
  have ctx := Malformed.invalid (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlockingIn caller.1) good small
  exact ⟨ctx.pushAccess image scanner free, ctx.outside, ctx.backing,
    ctx.contents, by omega, ctx.fits, ctx.limit⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Candidate
