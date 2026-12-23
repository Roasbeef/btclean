import BtcLean.Impl.ISA.RV64.EngineCandidateMemory
import BtcLean.Impl.ISA.RV64.EngineMalformedReturn

/-!
  # Scanner access to the RV64 unlocking slice

  The push-only scan uses a different stack frame from the ordinary
  parser. It reads the same script bytes and the opcode number at the
  start of each linked record.

  Checked claims:
  * All scanner reads and frame writes are permitted even for an
    incomplete final push.
  * The full linked scanner image and the opcode fields are available
    in the selected witness caller.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {g sp data cap : Word}
  {bytes : List UInt8}

/-- An incomplete token read requires the same scanner permissions
as a complete script of the same length. -/
theorem InvalidInput.pushAccess (ctx : InvalidInput p live m sp g data cap bytes)
    (image : ParserImage p live m sp g) (push : PushImage p live m sp)
    (free : StackClear live sp) : PushOnly.Access p (pushStack sp) g data bytes := by
  have code := (free _ _ image.next.2.2.1 image.next.2.2.2).2.1
  have sep := (free _ _ push.1.2.2.1 push.1.2.2.2).2.1
  have layout := ctx.access.layout
  refine ⟨⟨layout.next, layout.read.field 120 120 (by decide),
    layout.write.field 120 120 (by decide), ?_, ?_, ?_, ?_, ?_, ctx.access.guard, ?_,
    ctx.access.barrier, ?_, ctx.access.lookup, push.2⟩, push.1.2.1,
    sep.storeField 120 120 (by decide)⟩
  · exact (Spend.rvSlot (off := 120) (n := 8) layout.read layout.aligned
      (by decide) (by decide) (by decide)).1
  · rw [pushBottom]
    exact Spend.rvSlot layout.write layout.aligned (by decide) (by decide) (by decide)
  · rw [pushBottom]
    exact Spend.rvSlot layout.read layout.aligned (by decide) (by decide) (by decide)
  · rw [Scan.Clear, pushBottom]
    exact code.storeField 16 224 (by decide)
  · rw [pushBottom]
    exact ctx.access.tables.field 16 224 (by decide)
  · rw [Scan.Clear, pushBottom]
    exact ctx.access.guardFrame.storeField 16 224 (by decide)
  · rw [Scan.Clear, pushBottom]
    exact ctx.access.flag.storeField 16 224 (by decide)

end BtcLean.Impl.ISA.RV64.NewEngine

namespace BtcLean.Impl.ISA.RV64.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Tokenizer TokenizerImages SpendImages Spend Spend.Malformed NewEngine

set_option maxRecDepth 65536

private theorem executable {a : Word} {n : Nat}
    (ok : 0x10000 ≤ a.toNat ∧ a.toNat + n ≤ 0x400000) :
    Span permissions.executable a n := by
  refine interval (by omega) ?_
  intro x lo hi
  exact ⟨ok.1.trans lo, hi.trans_le ok.2⟩

private theorem opcode (op : UInt8) :
    DataAccess permissions.readable (record btcdRV64OpcodesBase op) 1 := by
  have bound := op.toNat_lt
  have low : op.toBitVec.toNat = op.toNat := rfl
  have atRecord : (record btcdRV64OpcodesBase op).toNat = 0xa74aa0 + op.toNat * 32 := by
    simp only [record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, low]
    change (0xa74aa0 + (op.toNat % 2 ^ 64 * 32) % 2 ^ 64) % 2 ^ 64 = _
    omega
  refine ⟨Nat.mod_one _, readable ?_⟩
  rw [atRecord]
  norm_num
  omega

variable {i count n : Nat} {sig pk : List UInt8} {m : Memory}

/-- The installed memory maps the exact push-only routine and permits
fetches from it and reads of the opcode byte in every record. -/
theorem pushImage (caller : WitnessCaller m i count n sig pk images) :
    PushImage permissions live m old :=
  ⟨⟨caller.1.mapped (i := 26) rfl, ⟨by decide, executable (by decide)⟩,
    high (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩, opcode⟩

/-- The push-only scanner can process the selected scriptSig up to the
script size limit, whether or not the last token is complete. -/
theorem pushInput (caller : WitnessCaller m i count n sig pk images)
    (small : sig.length ≤ 10000) (image : ParserImage permissions live m old 0x6000)
    (free : StackClear live old) :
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

end BtcLean.Impl.ISA.RV64.EngineWitness.Candidate
