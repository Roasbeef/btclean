import BtcLean.Impl.ISA.RV64.EvalDupHashStorage
import BtcLean.Impl.ISA.RV64.EvalInitialInherited

/-!
  # Reading HASH160 with a null signature vector

  Checked claims:
  * The HASH160 read preserves the empty entry and both keys.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Sequence (Context Incoming)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {bias fn sp data stop guard canary array : Word} {r : Nat → Word} {m heap out : Memory}
  {tail : List UInt8} {items : StackItems.Items} {count : Nat}

/-- The main array and the remaining program survive both the
second reader call and the following count store. -/
theorem vectorHashStorage
    (ctx : Context p live m r bias fn sp guard canary data stop (118 :: 169 :: tail))
    (stack : Incoming p live heap r items array count)
    (rest : ScriptRange heap (data + 1) stop (169 :: tail))
    (outside : (slots sp).Preserved 112 heap out) :
    Incoming p live (charged out sp 1) r items array count ∧
    ScriptRange (charged out sp 1) (data + 2) stop tail := by
  have same (a : Word) (k : Nat) (low : DisjointRead (sp + -112) 112 a k)
      (high : DisjointRead sp 1744 a k) :
      readLE (charged out sp 1) a k = readLE heap a k :=
    ((high.storeField 72 8 (by decide)).read_store _ _).trans (outside _ _ (clearSlots low high))
  have copy := ctx.copy
  have child := copy.copy.frame
  have parent := copy.reserved.frame
  have header := copy.copy.stackVec
  obtain ⟨contents, owned, slots⟩ := stack.contents
  refine ⟨⟨stack.pos, stack.fits, stack.header.after ?_,
    ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    stack.position, stack.marker⟩, ?_⟩
  · intro i hi
    exact same _ _ (header.2.2.2.2.field i 8 hi) (copy.reserved.away.flip.field i 8 hi)
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 stack.fits)
    exact same _ _ ((slots.apart (StackItems.prior _ child)).flip.field i k bound)
      ((slots.apart (StackItems.prior _ parent)).flip.field i k bound)
  · intro a k _ gap
    exact same _ _ (gap _ _ child) (gap _ _ parent)
  have suffix := rest.drop (k := 1) (by simp)
  rw [BitVec.add_assoc, show (1 : Word) + word 1 = 2 from rfl] at suffix
  apply suffix.after
  intro i hi
  have fits : 2 + tail.length ≤ (118 :: 169 :: tail).length := by
    simp only [List.length_cons]
    omega
  have low := ctx.prog.reader.script.1.field 2 _ fits
  have high := ctx.prog.script.1.field 2 _ fits
  have eq := same _ _ (low.field i 1 hi) (high.field i 1 hi)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.Eval.Dup
