import BtcLean.Impl.ISA.X86.ExecuteResumed
import BtcLean.Impl.ISA.X86.OpCheckSigAnswer
import BtcLean.Impl.ISA.X86.OpCheckSigInEngine

/-!
  # The x86-64 CHECKSIG opcode and the frames of its callers

  Checked claims:
  * The opcode keeps the frames of the dispatcher and the loop, the engine
    except for the length of the main stack, and the live bytes.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (CallersKept)
open BtcLean.Impl.ISA.X86.NewEngine (child)

variable {p : Permissions} {H : GoHeap} {live : Word → Prop} {old vm pair main b : Word}
  {m heap : Memory} {n d depth cost : Nat}

/-- What the opcode writes apart from new objects. The main stack had `d` items
below the operands. -/
abbrev late (old vm main : Word) (d : Nat) : List (Word × Nat) :=
  written vm main d ++ [(child old - 72 + 8, 40)]

/-- A range that the opcode leaves alone keeps its value if it holds neither
the length of the main stack nor the slot of the answer. -/
theorem read_late (held : StackArea.Held p H (area old depth))
    (e : GoEffect p writerAssert H (child old - 72) (late old vm main d) cost m heap)
    (span : Span ((area old depth).Spared H m) b n) (size : DisjointRead (vm + 296) 8 b n)
    (slot : DisjointRead (main + word (24 * d)) 24 b n) : readLE heap b n = readLE m b n := by
  refine e.read (span.mono fun _ s => s.safe) fun q one => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact size
  · exact slot
  exact fun i hi => held.off_high (off := 8) (span.2 i hi).away (show 8 + 40 ≤ 48 by decide)

/-- The engine apart from the length of its main stack is unchanged. -/
theorem Shared.engine_late (h : Shared H depth live old vm pair main m)
    (held : StackArea.Held p H (area old depth)) (objects : Separate live old vm pair main)
    (e : GoEffect p writerAssert H (child old - 72) (late old vm main d) cost m heap)
    (room : d < 1003) (off k : Nat) (fits : off + k ≤ 296 ∨ 304 ≤ off ∧ off + k ≤ 440) :
    readLE heap (vm + word off) k = readLE m (vm + word off) k := by
  refine read_late held e (h.engine.field off k (by omega)) ?_
    ((objects.table.storeField (24 * d) 24 (by omega)).field off k (by omega))
  refine DisjointRead.atOffsets vm fun j => ?_
  have := j.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change 8 ≤ (2 ^ 64 - 296 + _) % _
  omega

/-- The callers of the opcode find their frames, the engine and the live bytes
as before. -/
theorem Shared.callers (h : Shared H depth live old vm pair main m)
    (held : StackArea.Held p H (area old depth)) (objects : Separate live old vm pair main)
    (e : GoEffect p writerAssert H (child old - 72) (late old vm main d) cost m heap)
    (room : d < 1003) : CallersKept live old vm m heap := by
  refine ⟨fun off n low fits => ?_, fun off n fits gap => ?_, fun b n span away => ?_⟩
  · have at_ : child old + word off = child old + 32 + word (off - 32) := by
      rw [BitVec.add_assoc]
      congr 1
      change _ = word 32 + word (off - 32)
      rw [word, word, word, ← BitVec.ofNat_add, Nat.add_sub_of_le low]
    refine read_late held e ?_ ((objects.engineFrames.storeField 296 8 (by decide)).field off n
      fits) ((objects.itemsFrames.storeField (24 * d) 24 (by omega)).field off n fits)
    rw [at_]
    exact h.upper.field (off - 32) n (by omega)
  · exact h.engine_late held objects e room off n (by omega)
  exact read_late held e (h.live b n span away)
    ((objects.engine b n span).storeField 296 8 (by decide))
    ((objects.items b n span).storeField (24 * d) 24 (by omega))

end BtcLean.Impl.ISA.X86.OpCheckSig
