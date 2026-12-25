import BtcLean.Impl.ISA.GoFrameRaise
import BtcLean.Impl.ISA.RV64.ExecuteEngineFields
import BtcLean.Impl.ISA.X86.ExecuteSite
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # What one opcode changes on x86-64

  Checked claims:
  * The changes of consecutive opcodes compose.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (EngineKept)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Between two memories of the same script, the inputs are unchanged, at most
`cost` was taken from the heap, and only the counters of the engine and the
stack slots from `same` upwards may differ. -/
structure Since (p : Permissions) (H : GoHeap) (I : Word → Prop) (k : Site) (cost same : Nat)
    (m heap : Memory) : Prop where
  /-- The inputs are unchanged. -/
  frame : GoFrame p H (loopArea k.old k.depth) k.g I m heap
  /-- What was taken from the heap. -/
  grown : H.Grown cost m heap
  /-- The other fields of the engine are unchanged. -/
  engine : EngineKept k.vm m heap
  /-- The lower stack slots are unchanged. -/
  slots : ∀ off n : Nat, off + n ≤ 24 * same →
    readLE heap (k.main + word off) n = readLE m (k.main + word off) n
  /-- The assertion cache of the runtime stays valid. -/
  cached : writerAssert.Cached p H m → writerAssert.Cached p H heap

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {k : Site} {cost more same least : Nat}
  {m heap out : Memory}

/-- The start of a run. -/
theorem Since.refl (f : GoFrame p H (loopArea k.old k.depth) k.g I m m) :
    Since p H I k 0 same m m := ⟨f, .refl, .refl, fun _ _ _ => rfl, id⟩

/-- Two parts of a run. -/
theorem Since.trans (h : Since p H I k cost same m heap) (l : Since p H I k more same heap out) :
    Since p H I k (cost + more) same m out where
  frame := h.frame.trans l.frame
  grown := h.grown.trans l.grown
  engine := h.engine.trans l.engine
  slots off n fits := (l.slots off n fits).trans (h.slots off n fits)
  cached := l.cached ∘ h.cached

/-- A weaker statement about the slots and the heap. -/
theorem Since.mono (h : Since p H I k cost same m heap) (less : least ≤ same) (le : cost ≤ more) :
    Since p H I k more least m heap :=
  { h with
    grown := ⟨h.grown.live, h.grown.room.trans (Nat.add_le_add_left le _)⟩
    slots := fun off n fits => h.slots off n (by omega) }

end BtcLean.Impl.ISA.X86.Execute
