import BtcLean.Impl.ISA.Spend.SignatureParse
import BtcLean.Impl.ISA.X86.EcdsaRecord
import BtcLean.Impl.ISA.X86.ParserArgs

/-!
  # The inputs of the btcd signature parser on x86-64

  The parser reads the public key, the signature and the script flags of the
  engine.

  Checked claims:
  * The inputs of a routine lie outside its own frame.
  * They are the same after the steps of the routine.
  * The signature without its hash type is a slice too.
-/

namespace BtcLean.Impl.ISA.X86.SigParse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The slices and the flags that the parser reads. -/
structure Inputs (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (q : Args)
    (flags : Script.Flags) (sig key : List UInt8) : Prop where
  /-- The public key. -/
  keyAt : Slice (Reads p H a m) m q.key (word key.length) q.keyCap key
  /-- The signature with its hash type. -/
  sigAt : Slice (Reads p H a m) m q.sig (word sig.length) q.sigCap sig
  /-- The script flags are the first word of the engine. -/
  flagsAt : Source p H a m q.vm 4 ∧ readLE m q.vm 4 = flagWord flags
  /-- Both slices are script elements. -/
  short : key.length ≤ 520 ∧ sig.length ≤ 520
  /-- The signature has a hash type. -/
  filled : 0 < sig.length

variable {p : Permissions} {H : GoHeap} {a : StackArea} {m start : Memory} {q : Args} {g : Word}
  {flags : Script.Flags} {sig key : List UInt8} {k d top : Nat} {I : Word → Prop}

/-- The inputs of a routine are inputs below its frame. -/
theorem Inputs.within (h : Inputs p H a m q flags sig key) (f : GoFrame p H a g I start m)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Inputs p H (a.callee k d top) m q flags sig key :=
  { h with
    keyAt := { h.keyAt with span := h.keyAt.span.mono fun _ r => r.callee f.held deep fits }
    sigAt := { h.sigAt with span := h.sigAt.span.mono fun _ r => r.callee f.held deep fits }
    flagsAt := ⟨h.flagsAt.1.callee f.held deep fits, h.flagsAt.2⟩ }

/-- The steps of a routine keep its inputs. -/
theorem Inputs.after {L : Layout} {sp : Word} {depth cost : Nat} {l : Segwit.Fields}
    {heap : Memory} (h : Inputs p H ⟨sp, depth, L.top⟩ m q flags sig key)
    (k : Kept p H L sp g depth I start m l cost heap) :
    Inputs p H ⟨sp, depth, L.top⟩ heap q flags sig key := by
  have slice {src len cap : Word} {bytes : List UInt8}
      (h : Slice (Reads p H ⟨sp, depth, L.top⟩ m) m src len cap bytes) :
      Slice (Reads p H ⟨sp, depth, L.top⟩ heap) heap src len cap bytes :=
    { h with
      span := (k.source (Reads.source h.span)).reads
      bytes := fun i hi => (k.same (Reads.source h.span) i hi).trans (h.bytes i hi) }
  have same := k.load h.flagsAt.1 0 4 (by decide)
  rw [BitVec.add_zero] at same
  exact { h with
    keyAt := slice h.keyAt
    sigAt := slice h.sigAt
    flagsAt := ⟨k.source h.flagsAt.1, same.trans h.flagsAt.2⟩ }

/-- The signature without its hash type. -/
theorem Inputs.derAt (h : Inputs p H a m q flags sig key) :
    Slice (Reads p H a m) m q.sig (word sig.dropLast.length) q.sigCap sig.dropLast where
  size := rfl
  room := ⟨by have := h.sigAt.room.1; rw [List.length_dropLast]; omega, h.sigAt.room.2⟩
  span := by
    have inner := h.sigAt.span.field 0 sig.dropLast.length (by rw [List.length_dropLast]; omega)
    rwa [show q.sig + BitVec.ofNat 64 0 = q.sig from BitVec.add_zero _] at inner
  bytes i hi := by
    rw [List.getElem_dropLast]
    exact h.sigAt.bytes i (by rw [List.length_dropLast] at hi; omega)

end BtcLean.Impl.ISA.X86.SigParse
