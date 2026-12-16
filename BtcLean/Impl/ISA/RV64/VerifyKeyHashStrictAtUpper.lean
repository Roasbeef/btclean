import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictAtLower
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictSlots

/-!
  # RV64 reaches the upper scan on every strict first field

  The first field uses a measured copy if its significant suffix
  fits. The wide path preserves the second source and jumps straight
  to its load with the marker set.

  Checked claims:
  * Both paths leave the upper slot empty and its source intact.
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

/-- Only fitting fields pass through the measured copy stub.
The trace also covers the instructions after that copy and before
the next field or compact request. -/
def Route (upper : Bool) (ptr : Word) (n : Nat) (s t : State) : Prop :=
  if n ≤ 32 then
    ∃ z u, CheckedTrace permissions s z ∧ z.pc = coreRV64MemcpyPLTBase ∧
      Transfer upper ptr n z u ∧ CheckedTrace permissions u t
  else CheckedTrace permissions s t

/-- The second scan starts at its original source. The first
field either supplies the compact lower slot or sets the marker. -/
structure AtUpper (left right : List UInt8) (pad skip : Nat) (a c d : State) : Prop where
  /-- The trace records the call and response exactly when the width fits. -/
  path : Route false (signatureBuffer + 4 + word pad) left.length c d
  /-- The second byte load is next. -/
  pc : d.pc = site true
  /-- The frame pointer and the original destination and context remain live. -/
  held : PairHeld a.regs d.regs
  /-- The upper cursor names the original second payload. -/
  offset : d.regs 9 + d.regs 22 = secondPtr left pad ∧ d.regs 23 = word (skip + right.length)
  /-- The marker distinguishes precisely the oversized case. -/
  flag : d.regs 8 = if left.length ≤ 32 then 0 else 1
  /-- All parser saves remain readable. -/
  saved : DerSaved a.regs d.mem
  /-- The caller frame is protected throughout the first scan. -/
  frame : DerWrites a.mem d.mem
  /-- A fitting first field occupies the lower half. -/
  first : left.length ≤ 32 → Core.ScriptRange d.mem derInput (derInput + 32) (compactField left)
  /-- The second slot remains zero. -/
  zero : EmptySlot true d.mem
  /-- The entire original upper source remains in memory. -/
  last : Core.ScriptRange d.mem (secondPtr left pad)
    (secondPtr left pad + word (skip + right.length)) (shortContent right skip)

variable [supplied : Core.CallerMemory (BitVec 64)] {z : State}

/-- Both lower branches reach the same upper load with the correct
marker. Every fitting count uses the measured memcpy service. -/
theorem AtLower.next (first : AtLower left right pad skip a c z)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : StrictFields signature.dropLast left right pad skip) :
    ∃ d, AtUpper left right pad skip a c d := by
  have route := first.route
  by_cases fit : left.length ≤ 32
  · rw [ite_eq_left fit] at route
    have bound := pair.fit
    have lo : 0x4000000 ≤ (secondPtr left pad).toNat := by
      simp [secondPtr, word, signatureBuffer]
      omega
    have src := first.raw.span
    have top : (signatureBuffer + 4 + word (pad + left.length)).toNat ≤ 0x90000000 := by
      simp [signatureBuffer, word]
      omega
    have image := (h.writesBelow (der.scratch.trans first.frame.scratch)).image
      start.memory.inputs.image
    obtain ⟨u, copy⟩ := invoke route.2 route.1 image size fit
      ⟨by simp [signatureBuffer, word]; omega, by omega⟩
    obtain ⟨pc, keep, saved, frame⟩ := copy.after first.saved
    obtain ⟨lower, zero, tail⟩ := copy.lower first.slots.1 first.slots.2 first.raw first.tail lo
    have live := first.held.after keep
    have nextImage := (h.writesBelow (der.scratch.trans
      (first.frame.trans frame).scratch)).image start.memory.inputs.image
    obtain ⟨mapped, ex⟩ := (nextImage.pubKey size).2.2
    obtain ⟨d, go, entry, held, flag, idx, len, mem⟩ := Short.rightStart mapped ex live
      ((keep 23 (by decide)).trans first.offset.2) pair.right.2.1 (by omega)
    change u.pc = coreRV64ParseDerLaxBase + 316 at pc
    rw [← pc] at go
    refine ⟨d, ?_, entry, held, ⟨?_, len⟩, ?_, mem.symm ▸ saved,
      mem.symm ▸ first.frame.trans frame, fun _ => mem.symm ▸ lower, mem.symm ▸ zero,
      mem.symm ▸ tail⟩
    · rw [Route, ite_eq_left fit]
      exact ⟨z, u, first.path, route.1, copy, go⟩
    · rw [held.2.1, idx, keep 22 (by decide), first.offset.1]
      rfl
    rw [ite_eq_left fit, flag]
  rw [ite_eq_right fit] at route
  refine ⟨z, ?_, route.1, first.held, ⟨?_, first.offset.2⟩, ?_, first.saved, first.frame,
    fun ok => (fit ok).elim, first.slots.2, first.tail⟩
  · rw [Route, ite_eq_right fit]
    exact first.path
  · rw [first.held.2.1, first.offset.1]
    rfl
  rw [ite_eq_right fit, route.2]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
