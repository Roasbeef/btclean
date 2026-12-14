import BtcLean.Impl.ISA.RV64.EvalDupTemporary

/-!
  # Publishing a filled RV64 OP_DUP temporary

  The end store follows the byte copy. The fresh range lies
  outside the frame, so that store cannot touch the copied data.

  Checked claims:
  * The published temporary holds every original payload byte.
  * All other live reads survive publication.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

/-- Publishing the end after either copy preserves live reads
outside the temporary and leaves its header and bytes in agreement. -/
theorem filled {out : Memory}
    (frame : Span live sp 1744)
    (source : Span live buf bytes.length)
    (gap : DisjointRead sp 1744 buf bytes.length)
    (fresh : Heap.Fresh live p.readable p.writable 0 0 ptr bytes.length)
    (before : Heap.Preserved live (sp + 648) 24 m s.mem)
    (header : Output.Header s.mem (sp + 648) ptr ptr (ptr + word bytes.length))
    (kept : Keeps live s.mem u.mem)
    (bytesAt : ∀ i, ∀ hi : i < bytes.length, m (buf + word i) = bytes[i].toBitVec)
    (copied : ∀ i, i < bytes.length → u.mem (ptr + word i) = s.mem (buf + word i))
    (after : out = store64 u.mem (sp + 656) (ptr + word bytes.length)) :
    Heap.Preserved live (sp + 648) 24 m out ∧
      Output.Holds out (sp + 648) ptr (ptr + word bytes.length) bytes := by
  subst out
  have addr : sp + 648 + 8 = sp + 656 := by rw [BitVec.add_assoc]; rfl
  have temp : Span live (sp + 648) 24 := frame.field 648 24 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro a j h sep
    rw [← addr]
    exact ((sep.storeField 8 8 (by decide)).read_store _ _).trans
      ((kept.read h).trans (before a j h sep))
  · rw [← addr]
    exact (header.after fun i hi => kept.read (temp.field i 8 hi)).setFinish _
  intro i hi
  have safe := (fresh.apart frame).flip.storeField 656 8 (by decide)
  have atByte : Scan.Framed u.mem
      (store64 u.mem (sp + 656) (ptr + word bytes.length)) (sp + 656) 8 :=
    fun _ _ h => h.read_store _ _
  rw [atByte.byte safe hi, copied i hi,
    before.byte source (gap.storeField 648 24 (by decide)) hi, bytesAt i hi]

end BtcLean.Impl.ISA.RV64.Eval.Dup
