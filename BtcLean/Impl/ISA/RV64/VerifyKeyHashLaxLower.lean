import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxSelect
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxReject
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictAtUpper

/-!
  # The reached lower RV64 decision

  Checked claims:
  * The first scan supplies a measured source without losing either payload.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent LaxFields compactField keptDigits Faithful)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args EmptySlot)
open Strict (Route Transfer)
variable [supplied : Core.CallerMemory (BitVec 64)]
  {ptr address array : Word} {hash signature key left right : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g v w z : State} {pad skip : Nat}

/-- The parser has both checked payloads in the original source,
including the significant suffix named by the first decision. -/
def Lower (left right : List UInt8) (pad skip : Nat) (a c z : State) : Prop :=
  ∃ (u : State) (i j : Nat), CheckedTrace permissions c u ∧
    u.pc = coreRV64ParseDerLaxBase + 294 ∧ u.mem = c.mem ∧ u.regs 12 = word (pad + left.length) ∧
    u.regs 15 = word i ∧ u.regs 22 = word j ∧ u.regs 23 = word (skip + right.length) ∧
    Source c.mem (signatureBuffer + word i) left pad ∧
    Source c.mem (signatureBuffer + word j) right skip ∧
    CheckedTrace permissions u z ∧
    Decision false a.regs u.regs c.mem (signatureBuffer + word i + word pad) left.length z

/-- Both original INTEGERs are read after the actual compact initialization.
The checked lower scan preserves the original upper cursor. -/
theorem reachLower (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (limit : signature.length ≤ 520)
    (fields : LaxFields signature.dropLast left right pad skip) (reply : CompactReply b c) :
    ∃ z, Lower left right pad skip a c z := by
  obtain ⟨image, pc, held, total, data⟩ := entry init start h der size limit reply
  obtain ⟨u, run, next, live, mem, i, j, after, trailing, lo, len, hi, count, first, second⟩ :=
    success image held total data fields
  rw [← pc] at run
  rw [shortContent, List.length_append, List.length_replicate] at len count
  have cur : Cursor false a.regs u.regs u.regs (signatureBuffer + word i)
      (pad + left.length) := by
    refine ⟨live, ?_, len, rfl, rfl⟩
    change u.regs 9 + u.regs 15 = _
    rw [live.2.1, lo]
  obtain ⟨z, path, result⟩ := first.source.select image cur fields.left
  rw [show scalarSite false (pad + left.length) = u.pc from next.symm, ← mem] at path
  exact ⟨z, u, i, j, run, next, mem, len, lo, hi, count, first.source, second.source,
    path, result⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
