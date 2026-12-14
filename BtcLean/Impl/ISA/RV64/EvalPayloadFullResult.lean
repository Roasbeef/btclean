import BtcLean.Impl.ISA.RV64.EvalPayloadFullInsert

/-!
  # The relocated RV64 vector and the protected interpreter frame

  The old backing array can be overwritten by sized delete. Each
  header now lives at the same index in the new array. The reader,
  its allocation and the rest of the interpreter frame are separate
  from both the helper frame and the published stack header.

  Checked claims:
  * The active stack has one more element and twice its old capacity.
  * The reader keeps its exact data and its potentially larger capacity.
  * The saved cursor and all other interpreter slots are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Full

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)
open Spare (Held Ready)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp guard canary old array buf ptr a : Word} {m heap out : Memory}
  {s t u v : State} {r regs rs : Nat → Word} {d n k cap : Nat} {bytes : List UInt8}
  {op : UInt8} {token : Script.Token} {tail rest : List UInt8}

/-- The full-stack insertion retains each old header at the same
index of the new array and appends the reader contents at the end. -/
structure Result (live : Word → Prop) (r : Nat → Word) (old array buf ptr : Word)
    (d cap : Nat) (bytes : List UInt8) (m out : Memory) : Prop where
  /-- The new array has room for twice the original number of items. -/
  stack : Output.Header out (r 9) array (array + word (24 * (d + 1)))
    (array + word (24 * (2 * d)))
  /-- The appended item points at a copy of the exact bytes. -/
  top : Output.Holds out (array + word (24 * d)) ptr (ptr + word bytes.length) bytes
  /-- Earlier elements retain their original three pointers. -/
  earlier : ∀ j, j < d → ∀ a b c, Output.Header m (old + word (24 * j)) a b c →
    Output.Header out (array + word (24 * j)) a b c
  /-- The current reader vector can be reused on the next iteration. -/
  reader : Output.Holds out (r 2 + 312) buf (buf + word cap) bytes
  /-- Earlier payloads and live reads outside the changed regions survive. -/
  kept : Eval.Copy.Kept live (r 2) (r 9) m out
  /-- The whole active interpreter frame is unchanged. -/
  frame : ∀ i k, i + k ≤ 1744 →
    readLE out (r 2 + word i) k = readLE m (r 2 + word i) k

/-- The caller's cursor still points past the whole push, including
any extra bytes used to encode its length. -/
theorem Result.position (h : Result live r old array buf ptr d cap token.data m out)
    (cursor : readLE m (r 2 + 208) 8 = a + word token.byteSize) :
    readLE out (r 2 + 208) 8 = a + word token.byteSize :=
  (h.frame 208 8 (by decide)).trans cursor

private theorem keepByte {i : Nat}
    (keep : Eval.Copy.Kept live sp ptr m out)
    (span : Span live a n) (low : DisjointRead (sp + -112) 112 a n)
    (away : DisjointRead ptr 24 a n) (hi : i < n) :
    out (a + word i) = m (a + word i) := by
  have fits : i + 1 ≤ n := hi
  have same := keep _ _ (span.field i 1 fits) (low.field i 1 fits) (away.field i 1 fits)
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The helper's return leaves all caller slots and the reader's
occupied bytes intact, and the new stack contains the appended copy. -/
theorem Layout.result (env : Layout p live m base guard canary r old buf d cap bytes)
    (site : Called base r regs old d)
    (grown : StackCopy.Grown live regs (r 2 + -112) old array ptr d m bytes t) :
    Result live r old array buf ptr d cap bytes m t.mem := by
  obtain ⟨_, _, stack, top, move, keep⟩ := grown
  rw [site.2.1] at stack keep
  have frame (i k : Nat) (ok : i + k ≤ 1744) :=
    keep _ _ (env.frame.field i k ok) ((belowReader (r 2)).field i k ok)
      (env.outside.field i k ok)
  refine ⟨stack, top, move, ⟨env.reader.1.after ?_, ?_⟩, keep, frame⟩
  · intro i hi
    exact keep _ _ ((env.frame.field 312 24 (by decide)).field i 8 hi)
      (((belowReader (r 2)).field 312 24 (by decide)).field i 8 hi)
      ((env.outside.field 312 24 (by decide)).field i 8 hi)
  · intro i hi
    exact (keepByte keep env.source env.low env.separate (hi.trans_le env.fits)).trans
      (env.reader.2 i hi)

/-- The interpreter's reciprocal for division by three remains mapped
and readable across all writes and the release of the old array. -/
theorem Layout.inverse (env : Layout p live m base guard canary r old buf d cap bytes)
    (keep : Eval.Copy.Kept live (r 2) (r 9) m out) :
    Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree out ∧
    DataAccess p.readable (base + 0x2ab478#64) 8 := by
  have inv := env.growth.inv
  rw [BitVec.add_assoc] at inv
  refine ⟨?_, inv.2.1⟩
  intro i hi
  exact (keepByte keep env.constant inv.2.2 env.table hi).trans (inv.1 i hi)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Full
