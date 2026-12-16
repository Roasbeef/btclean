import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubLeft

/-!
  # The right RV64 scalar copy

  The second memcpy writes above the first integer and below
  the guard. The next context load sees the intact saved registers
  and the complete 64-byte input.

  Checked claims:
  * The right copy completes the measured compact input without changing the saved frame.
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

/-- Both copies have completed at the context load for the compact parser. -/
structure AfterRight (left right : List UInt8) (a d e : State) : Prop where
  /-- The checked second branch reaches and uses the right memcpy site. -/
  path : ∃ call, CheckedTrace permissions d call ∧ ScalarMoved true call e
  /-- The client is back at the context load. -/
  pc : e.pc = coreRV64ParseDerLaxBase + 550
  /-- The saved operands and zero overflow flag survive the call. -/
  held : PairHeld a.regs e.regs ∧ e.regs 8 = 0
  /-- The saved words and guard are intact. -/
  saved : DerSaved a.regs e.mem
  /-- No write escapes the DER scratch and output object. -/
  frame : DerWrites a.mem e.mem
  /-- The two payloads occupy the entire compact input in their original order. -/
  bytes : Core.ScriptRange e.mem derInput (derInput + 64) (left ++ right)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- If the right payload also starts with a nonzero byte then the second
copy appends all its bytes after the first payload in the temporary array. -/
theorem AfterLeft.copyRight (first : AfterLeft left right a c d)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : Pair32 signature.dropLast left right)
    (nonzero : right.head? ≠ some 0) :
    ∃ e, AfterRight left right a d e := by
  have trace := h.writesBelow (der.scratch.trans first.frame.scratch)
  have image := trace.image start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨z, path, site, args, regs, flag, eq⟩ :=
    derRightCall mapped ex first.held first.offset.1 first.offset.2
      (derHead first.last pair.2.1 nonzero)
  rw [← first.pc] at path
  obtain ⟨e, copied⟩ := args.invoke site (image.trace path) size
  have input := copied.input (eq.symm ▸ first.first) (eq.symm ▸ first.last) pair.1 pair.2.1
  exact ⟨e, ⟨z, path, copied⟩, copied.pc,
    ⟨regs.after copied.kept, (copied.kept 8 (by decide)).trans flag⟩,
    copied.saved (eq.symm ▸ first.saved), first.frame.trans (eq ▸ copied.frame), input⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
