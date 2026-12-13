import BtcLean.Impl.ISA.RV64.EvalPayloadRead
import BtcLean.Impl.ISA.RV64.EvalCopyCall

/-!
  # The live interpreter frame after reading push data on RV64

  The reader can change its own frame, two references and the new
  vector. The allocator may also change bytes outside the live set.

  Checked claims:
  * Every live external read outside the reader and interpreter
    frames survives the call.
  * All interpreter words outside the three outputs keep their values.
  * The three saved reference addresses remain valid.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {live : Word → Prop} {m out : Memory} {sp a : Word} {n : Nat}

/-- The live bytes outside the reader's frame, the caller references
and the 24-byte vector retain their initial values. -/
def Kept (live : Word → Prop) (sp : Word) (m out : Memory) : Prop :=
  Output.Retained live (slots sp) 112 (sp + -112) 16 (sp + 312) 0 0 m out

/-- A live external read outside the two stack frames survives the reader. -/
theorem Kept.external (h : Kept live sp m out)
    (span : Span live a n) (low : DisjointRead (sp + -112) 112 a n)
    (high : DisjointRead sp 1744 a n) : readLE out a n = readLE m a n :=
  h a n ⟨span, fun i hi => le_trans (by decide : 16 ≤ 112) (low i hi),
    clearSlots low high, high.storeField 312 24 (by decide), fun _ _ => Nat.zero_le _⟩

/-- The reader preserves a live word outside the opcode, cursor and
vector fields, including every saved interpreter register. -/
theorem Kept.slot (h : Kept live sp m out) (span : Span live sp 1744)
    (off : Word) (fits : off.toNat + 8 ≤ 1744)
    (refs : off.toNat + 8 ≤ 204 ∨ 216 ≤ off.toNat)
    (vec : off.toNat + 8 ≤ 312 ∨ 336 ≤ off.toNat) :
    readLE out (sp + off) 8 = readLE m (sp + off) 8 := by
  have child : DisjointRead (sp + -112) 112 (sp + off) 8 := by
    simpa using (belowReader sp).field off.toNat 8 fits
  refine h _ _ ⟨by simpa using span.field off.toNat 8 fits,
    fun i hi => le_trans (by decide : 16 ≤ 112) (child i hi),
    ⟨child, ?_, ?_⟩, ?_, fun _ _ => Nat.zero_le _⟩
  · apply DisjointRead.atOffsets sp
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 208 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  · apply DisjointRead.atOffsets sp
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 4 ≤ (2 ^ 64 - 204 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  · apply DisjointRead.atOffsets sp
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 24 ≤ (2 ^ 64 - 312 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega

/-- The interpreter's three stored pointers are still valid after allocation. -/
theorem Kept.refs (h : Kept live sp m out) (span : Span live sp 1744)
    (refs : References m sp) : References out sp := by
  simp (disch := decide) only [References, h.slot span]
  exact refs

end BtcLean.Impl.ISA.RV64.Eval.Payload
