import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterHashKind
import BtcLean.Impl.ISA.X86.InterpreterHasher

/-!
  # The start of the hash opcodes on x86-64

  The five hash opcodes share one handler. It requests a vector of twenty
  or 32 bytes for the result.

  Checked claims:
  * The machine steps before the request.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out place stop a b : Word} {r : Nat → Word}
  {f : Flags} {n count : Nat}

/-- Storing the value that is already there changes nothing. -/
theorem same_store {a : Word} (at_ : readLE m a 8 = vec) : storeLE 8 m a vec = m := by
  funext x
  simp only [storeLE]
  split
  · next lt =>
    rw [← at_, readLE_byte m a (by decide) lt]
    exact congrArg m (by bv_omega)
  · rfl

/-- Run another part of the code. -/
theorem andThen {s : State} {P Q : State → Prop} (h : CheckedArrives p s P)
    (more : ∀ t, P t → CheckedArrives p t Q) : CheckedArrives p s Q := by
  obtain ⟨pc, t, first, mid⟩ := h
  obtain ⟨-, u, path, done⟩ := more t mid
  exact ⟨pc, u, first.trans path, done⟩

/-- The opcode determines the size of the result. -/
private theorem hashSize {head : Word} (k : HashKind) (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (code : r 6 = word k.byte) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64) (at_ : head = out + word (24 * count))
    (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 2564, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 2645 ∧
      t.fsBase = fs ∧ t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j =
        put (put (put r 3 (word k.width)) 13 head) 14 (word k.width) j) ∧ t.mem = m) := by
  have full := linked
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2564 = Piece.hash.base + 0 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have back : out + (head + (24#64 + (-out + 18446744073709551592#64))) = head := by bv_omega
  x86_steps 2 linked ex room [top, frame, vecAt, first, last, some, long,
    end_cancels, Bool.false_eq_true, ↓reduceIte, Counts.span, Counts.distance]
  cases k <;> simp only [HashKind.byte] at code
  case ripemd160 | sha1 =>
    x86_steps 1 linked ex room [code]
    rw [ite_eq_left (by decide)]
    refine enterPiece .tail 118 full (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    x86_steps 1 code exT room [top]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top,
      by simp [calleeSaved, put_apply, HashKind.width, back], rfl⟩
  case hash160 =>
    x86_steps 1 linked ex room [code]
    rw [ite_eq_right (by decide)]
    x86_steps 1 linked ex room [code]
    refine enterPiece .tail 118 full (by decide) fun code exT => ?_
    simp only [Piece.image] at code exT
    x86_steps 1 code exT room [top]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top,
      by simp [calleeSaved, put_apply, HashKind.width, back], rfl⟩
  case sha256 | hash256 =>
    x86_steps 1 linked ex room [code]
    rw [ite_eq_right (by decide)]
    x86_steps 1 linked ex room [code]
    rw [ite_eq_right (by decide)]
    x86_steps 1 linked ex room [code] 81
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top,
      by simp [calleeSaved, put_apply, HashKind.width, back], rfl⟩

/-- The result gets a block. -/
private theorem hashRequest {w : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (size : r 3 = word w) :
    CheckedArrives p ⟨evalEntry + 2645, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(960#64, 24)]) m heap ∧
      Calling sp fs r heap (HeapService.new).base (evalEntry + 2675) t ∧ t.regs 7 = word w) := by
  refine enterPiece .hash 81 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  x86_steps 3 code ex room [top, frame, size]
  refine ⟨by dsimp only; decide, _, .refl, _, ?_, ⟨by dsimp only [HeapService.base]; decide,
    rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl⟩
  spot_changes

/-- The top element is found, and the result gets a block. -/
theorem hashEnter {head : Word} (k : HashKind) (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (code : r 6 = word k.byte) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = head + 24#64) (at_ : head = out + word (24 * count))
    (small : count ≤ 8000511) :
    CheckedArrives p ⟨evalEntry + 2564, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(960#64, 24)]) m heap ∧
      Calling sp fs (put (put (put r 3 (word k.width)) 13 head) 14 (word k.width)) heap
        (HeapService.new).base (evalEntry + 2675) t ∧ t.regs 7 = word k.width) := by
  refine andThen (hashSize k linked room top frame code vecAt read first last at_ small) ?_
  rintro ⟨pc, r', f', m', fs'⟩ ⟨pcE, tls, top', kept, same⟩
  dsimp only at *
  subst pcE tls same
  have each := calleeSaved_all.mp kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at each
  refine andThen (hashRequest linked room top' (each.2.1.trans frame) each.1) ?_
  rintro t ⟨heap, keep, call, size⟩
  exact ⟨call.pc ▸ by dsimp only [HeapService.base]; decide, t, .refl, heap, keep,
    ⟨call.pc, call.tls, call.mem, call.top, fun j mem => (call.kept j mem).trans (kept j mem)⟩,
    size⟩

end BtcLean.Impl.ISA.X86.Interpreter
