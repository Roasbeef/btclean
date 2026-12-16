import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictAtUpper
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictUpper

/-!
  # RV64 chooses the compact input or the clearing block

  The upper scan and its optional copy respect the marker from
  the first scan. The lower field can force a reset even when the
  upper field itself fits.

  Checked claims:
  * Every strict signature reaches one of the two measured compact paths.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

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

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

/-- Both field scans have finished. A pair of fitting payloads
leaves the compact values in memory. Any excessive width selects
the common clearing sequence. -/
structure Staged (left right : List UInt8) (pad skip : Nat) (a d e : State) : Prop where
  /-- Only fitting right fields pass through the second measured copy. -/
  path : Route true (secondPtr left pad + word skip) right.length d e
  /-- The context and both destination pointers survive. -/
  held : PairHeld a.regs e.regs
  /-- All saved words and the guard are unchanged. -/
  saved : DerSaved a.regs e.mem
  /-- Only the DER scratch and output object can have changed. -/
  frame : DerWrites a.mem e.mem
  /-- The width checks determine the next instruction and the compact input. -/
  ready : if left.length ≤ 32 ∧ right.length ≤ 32 then
      e.pc = coreRV64ParseDerLaxBase + 550 ∧ e.regs 8 = 0 ∧
      Core.ScriptRange e.mem derInput (derInput + 64) (compactField left ++ compactField right)
    else e.pc = coreRV64ParseDerLaxBase + 350

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The upper scan either prepares both measured compact integers
or sends the caller to the shared clearing code. A wide lower
field selects that code after any fitting upper copy. -/
theorem AtUpper.stage (first : AtUpper left right pad skip a c d)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : StrictFields signature.dropLast left right pad skip) :
    ∃ e, Staged left right pad skip a d e := by
  have image := (h.writesBelow (der.scratch.trans first.frame.scratch)).image
    start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  have fit := pair.fit
  have lo : 0x4000000 ≤ (secondPtr left pad).toNat := by
    simp [secondPtr, word, signatureBuffer]
    omega
  have hi : (secondPtr left pad + word (skip + right.length)).toNat ≤ 0x90000000 := by
    simp [secondPtr, word, signatureBuffer]
    omega
  obtain ⟨z, path, held, same, route⟩ := upper mapped ex first.held first.offset.1
    first.offset.2 pair.right (by omega) first.last lo hi
  rw [← first.pc] at path
  by_cases small : right.length ≤ 32
  · rw [ite_eq_left small] at route
    have src := payload first.last
    have startAt := src.span
    have bound := first.last.span
    simp only [shortContent, List.length_append, List.length_replicate] at bound
    obtain ⟨u, copy⟩ := invoke route.2.1 route.1 (image.trace path) size small (by omega)
    obtain ⟨pc, keep, saved, frame⟩ := copy.after (same.symm ▸ first.saved)
    have live := held.after keep
    have flag := ((keep 8 (by decide)).trans route.2.2).trans first.flag
    have changes := first.frame.trans (same ▸ frame)
    change u.pc = coreRV64ParseDerLaxBase + 550 at pc
    by_cases lower : left.length ≤ 32
    · rw [ite_eq_left lower] at flag
      refine ⟨u, ?_, live, saved, changes, ?_⟩
      · rw [Route, ite_eq_left small]
        exact ⟨z, u, path, route.1, copy, .refl⟩
      rw [ite_eq_left (And.intro lower small)]
      exact ⟨pc, flag, copy.both (same.symm ▸ first.zero) (same.symm ▸ src)
        (same.symm ▸ first.first lower) lower⟩
    rw [ite_eq_right lower] at flag
    have installed := (h.writesBelow (der.scratch.trans changes.scratch)).image
      start.memory.inputs.image
    obtain ⟨current, access⟩ := (installed.pubKey size).2.2
    obtain ⟨e, back, reset, held', eq⟩ := marked current access live flag
    rw [← pc] at back
    refine ⟨e, ?_, held', eq.symm ▸ saved, eq.symm ▸ changes, ?_⟩
    · rw [Route, ite_eq_left small]
      exact ⟨z, u, path, route.1, copy, back⟩
    rw [ite_eq_right (fun fit => lower fit.1)]
    exact reset
  rw [ite_eq_right small] at route
  refine ⟨z, ?_, held, same.symm ▸ first.saved, same.symm ▸ first.frame, ?_⟩
  · rw [Route, ite_eq_right small]
    exact path
  rw [ite_eq_right (fun fit => small fit.2)]
  exact route

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
