import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortRightStep

/-!
  # The two RV64 zero-scan cursors

  The two loops use different registers and different back edges.
  Both maintain one live source and a positive remaining length.

  Checked claims:
  * Either cursor advances over one measured zero while preserving the memory.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}


/-- Each scan returns to the byte load belonging to its INTEGER. -/
def site (upper : Bool) : Word :=
  coreRV64ParseDerLaxBase + if upper then 332 else 284

/-- The live cursor names the original input plus the skipped zeros.
The first loop also preserves the offset and length of the second. -/
def Cursor (upper : Bool) (r old q : Nat → Word) (ptr : Word) (n : Nat) : Prop :=
  PairHeld r q ∧
  if upper then
    q 8 = 0 ∧ q 9 + q 22 = ptr ∧ q 23 = word n
  else
    q 11 = ptr ∧ q 9 + q 15 = q 11 ∧ q 12 = word n ∧ q 22 = old 22 ∧ q 23 = old 23

/-- Both loops move the cursor past the loaded zero and return to
their own load when at least one significant byte remains. -/
theorem step {upper : Bool} {old : Nat → Word} {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (atByte : Cursor upper r old q ptr (n + 1)) (pos : 0 < n) (lt : n < 128)
    (access : DataAccess permissions.readable ptr 1) (head : readLE m ptr 1 = 0) :
    ∃ next, CheckedTrace permissions ⟨site upper, q, m⟩ ⟨site upper, next, m⟩ ∧
      Cursor upper r old next (ptr + 1) n := by
  cases upper
  · obtain ⟨held, src, off, len, idx, size⟩ := atByte
    obtain ⟨t, path, pc, live, start, bias, count, keep, kept, mem⟩ :=
      leftStep mapped ex held src off len pos lt access head
    refine ⟨t.regs, ?_, live, start, bias, count, keep.trans idx, kept.trans size⟩
    have eq : t = ⟨site false, t.regs, m⟩ := by
      conv => lhs; change State.mk t.pc t.regs t.mem
      rw [pc, mem]
      rfl
    exact eq ▸ path
  obtain ⟨held, flag, src, len⟩ := atByte
  obtain ⟨t, path, pc, live, clear, start, count, mem⟩ :=
    rightStep mapped ex held flag src len pos lt access head
  refine ⟨t.regs, ?_, live, clear, start, count⟩
  have eq : t = ⟨site true, t.regs, m⟩ := by
    conv => lhs; change State.mk t.pc t.regs t.mem
    rw [pc, mem]
    rfl
  exact eq ▸ path

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
