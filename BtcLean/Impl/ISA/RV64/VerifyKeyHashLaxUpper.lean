import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxLower

/-!
  # The lower RV64 scalar copy and overflow routes

  Checked claims:
  * Both lower decisions preserve the upper registers, source and empty temporary.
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

/-- The second scan has its original source, all lower bytes if they fit and
the original saved frame. A measured overflow bypasses the first copy. -/
structure Upper (left right : List UInt8) (pad skip : Nat) (a c d : State) : Prop where
  /-- The trace uses the actual first source pointer on the copy branch. -/
  path : ∃ i, Source c.mem (signatureBuffer + word i) left pad ∧
    Route false (signatureBuffer + word i + word pad) left.length c d
  /-- The reached site determines the marker before either upper test. -/
  pc : d.pc = coreRV64ParseDerLaxBase + if left.length ≤ 32 then 316 else 514
  /-- The original object and both compact slots are still addressed. -/
  held : PairHeld a.regs d.regs
  /-- All parser saves remain readable. -/
  saved : DerSaved a.regs d.mem
  /-- The lower copy preserves the caller's live data. -/
  frame : DerWrites a.mem d.mem
  /-- When present, the lower field is right-aligned in its temporary slot. -/
  first : left.length ≤ 32 → Core.ScriptRange d.mem derInput (derInput + 32) (compactField left)
  /-- The upper slot remains empty. -/
  zero : EmptySlot true d.mem
  /-- The actual upper registers retain the full second payload. -/
  second : Source d.mem (d.regs 9 + d.regs 22) right skip ∧
    d.regs 23 = word (skip + right.length)

/-- The first decision leads through the checked copy and its return
when the significant bytes fit. Every other width selects the marker. -/
theorem Lower.next (first : Lower left right pad skip a c z) (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (reply : CompactReply b c) :
    ∃ d, Upper left right pad skip a c d := by
  obtain ⟨u, i, j, run, _, _, _, _, hi, count, loSrc, hiSrc, trace, held, same, branch⟩ := first
  obtain ⟨_, _, saved, frame, _⟩ := init.resumed reply
  obtain ⟨low, high⟩ := Short.zeroes init reply
  by_cases fit : left.length ≤ 32
  · rw [ite_eq_left fit] at branch
    obtain ⟨pc, args, idx, len⟩ := branch
    have image := (h.writesBelow (der.scratch.trans frame.scratch)).image start.memory.inputs.image
    obtain ⟨d, copy⟩ := Strict.invoke args pc (same.symm ▸ image) size fit loSrc.span
    obtain ⟨ret, keep, saves, write⟩ := copy.after (same.symm ▸ saved)
    obtain ⟨lower, zero, data⟩ := copy.lower (same.symm ▸ low) (same.symm ▸ high)
      (same.symm ▸ Short.payload loSrc.bytes) (same.symm ▸ hiSrc.bytes) hiSrc.lo
    have live := held.after keep
    refine ⟨d, ⟨i, loSrc, ?_⟩, ?_, live, saves, frame.trans (same ▸ write), fun _ => lower,
      zero, ?_, (keep 23 (by decide)).trans (len.trans count)⟩
    · rw [Strict.Route, ite_eq_left fit]
      exact ⟨z, d, run.trans trace, pc, copy, .refl⟩
    · rw [ite_eq_left fit]
      exact ret
    rw [live.2.1, keep 22 (by decide), idx, hi]
    exact ⟨hiSrc.limit, hiSrc.lo, hiSrc.hi, data⟩
  rw [ite_eq_right fit] at branch
  obtain ⟨idx, len⟩ := branch.2 rfl
  refine ⟨z, ⟨i, loSrc, ?_⟩, ?_, held, same.symm ▸ saved, same.symm ▸ frame,
    fun small => (fit small).elim, same.symm ▸ high, ?_, len.trans count⟩
  · rw [Strict.Route, ite_eq_right fit]
    exact run.trans trace
  · rw [ite_eq_right fit]
    exact branch.1
  rw [held.2.1, idx, hi, same]
  exact hiSrc

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
