import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPayloads

/-!
  # The left RV64 scalar copy

  Follow the checked parser from its zero initializer through both
  short-form length tests and the first memcpy. The next call can
  read the original second integer directly from the shorter vector.

  Checked claims:
  * The reached first copy installs exactly the left 32 bytes and keeps the second payload.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

/-- The left integer has moved into the temporary array. The right
one remains in the original buffer with offset and size in registers. -/
structure AfterLeft (left right : List UInt8) (a c d : State) : Prop where
  /-- The checked route reaches the first stub and copies its argument. -/
  path : ∃ call, CheckedTrace permissions c call ∧ ScalarMoved false call d
  /-- Control has returned to the right-hand size check. -/
  pc : d.pc = coreRV64ParseDerLaxBase + 316
  /-- The live registers retain the original input and output. -/
  held : PairHeld a.regs d.regs
  /-- The last integer starts at byte 38 and occupies the rest of the input. -/
  offset : d.regs 22 = 38 ∧ d.regs 23 = 32
  /-- All original register saves survive. -/
  saved : DerSaved a.regs d.mem
  /-- Only the DER scratch and destination object may have changed. -/
  frame : DerWrites a.mem d.mem
  /-- The left half of the compact array contains the first integer. -/
  first : Core.ScriptRange d.mem derInput (derInput + 32) left
  /-- The second integer still occupies its original source range. -/
  last : Core.ScriptRange d.mem (signatureBuffer + 38) (signatureBuffer + 70) right

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A pair of full-width integers with nonzero first head reaches the first
copy with an exact 32-byte count and returns with that integer installed. -/
theorem AtCompact.copyLeft (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : Pair32 signature.dropLast left right)
    (nonzero : left.head? ≠ some 0) (reply : CompactReply b c) :
    ∃ d, AfterLeft left right a c d := by
  obtain ⟨pc, kept, saved, frame, _⟩ := init.resumed reply
  have fields := init.fields start h der pair reply
  have trace := h.writesBelow (der.scratch.trans frame.scratch)
  have image := trace.image start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨_, _, _, src, count, _⟩ := der.entry
  have held : PairHeld a.regs c.regs :=
    ⟨kept.1, kept.2.2.1.trans src, kept.2.2.2⟩
  have len : c.regs 8 = 70 := by rw [kept.2.1, count]; simp [pair.2.2, pair.1, pair.2.1, word]
  obtain ⟨u, first, one, hold, n, length, pos, same⟩ := derFirst mapped ex held len fields
  rw [← pc] at first
  obtain ⟨p, next, two, live, data, width, off, last, mem⟩ :=
    derSecond mapped ex hold n length pos fields
  rw [← one, ← same] at next
  obtain ⟨z, final, site, args, regs, offset, bytes, eq⟩ :=
    derLeftCall mapped ex live data width off last
      (derHead fields.2.2.2.2.2.2.1 pair.1 nonzero)
  rw [← two, ← mem] at final
  have via := (first.trans next).trans final
  obtain ⟨d, copied⟩ := args.invoke site (image.trace via) size
  have payloads := copied.firstRange (eq.symm ▸ fields) pair.1 pair.2.1
  refine ⟨d, ⟨z, via, copied⟩, copied.pc, regs.after copied.kept, ⟨?_, ?_⟩,
    copied.saved (eq.symm ▸ saved), frame.trans (eq ▸ copied.frame), payloads.1, payloads.2⟩
  · exact (copied.kept 22 (by decide)).trans offset
  · exact (copied.kept 23 (by decide)).trans bytes

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
