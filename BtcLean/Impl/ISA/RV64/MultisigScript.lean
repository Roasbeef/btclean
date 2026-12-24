import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.MultisigTables

/-!
  # The script code in btcd's RV64 opcodeCheckMultiSig

  The script code is a part of the current script or a new heap object. The
  removal of the signatures makes it shorter.

  Checked claims:
  * The script code keeps its bytes while the opcode writes its frame and the
    records.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The slice at `src` with capacity `cap` holds the script code. No signature
record meets it. -/
structure Scripted (p : Permissions) (H : GoHeap) (sp : Word) (depth : Nat) (recs : List Word)
    (src : Word) (cap : Nat) (code : List UInt8) (m : Memory) : Prop where
  /-- The bytes lie in readable memory in use, outside the stack area. -/
  source : Source p H ⟨sp, depth, 648⟩ m src code.length
  /-- The bytes. -/
  bytes : Deletion.Stored src code m
  /-- No record meets them. -/
  clear : ∀ rec ∈ recs, DisjointRead rec 32 src code.length
  /-- The slice fits its capacity, which is a valid Go slice capacity. -/
  room : code.length ≤ cap ∧ cap < 2 ^ 63
  /-- The length is in the range of the byte routines. -/
  small : code.length < 2 ^ 31

variable {p : Permissions} {H : GoHeap} {sp src : Word} {depth cap cost : Nat} {recs : List Word}
  {code : List UInt8} {m heap : Memory} {rs : List (Word × Nat)}

/-- A stretch that spares the script code. -/
theorem Scripted.keep (h : Scripted p H sp depth recs src cap code m)
    (s : GoSpent H sp rs cost m heap) (clear : Clear rs src code.length) :
    Scripted p H sp depth recs src cap code heap where
  source := ⟨h.source.1, h.source.2.1.mono fun _ safe => safe.grown s.grown, h.source.2.2⟩
  bytes i hi := (s.kept _ (h.source.2.1.2 i hi) fun r one => clear r one i hi).trans (h.bytes i hi)
  clear := h.clear
  room := h.room
  small := h.small

/-- The ranges lie in the frame. -/
def Inside (sp : Word) (rs : List (Word × Nat)) : Prop :=
  ∀ r ∈ rs, ∃ off, r.1 = sp + word off ∧ off + r.2 ≤ 648

/-- One range of the frame. -/
theorem Inside.one {off n : Nat} (fits : off + n ≤ 648) : Inside sp [(sp + word off, n)] :=
  fun r one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨off, rfl, fits⟩

/-- Writes to the frame spare the script code. -/
theorem Scripted.spent (h : Scripted p H sp depth recs src cap code m)
    (held : StackArea.Held p H ⟨sp, depth, 648⟩) (s : GoSpent H sp rs cost m heap)
    (inside : Inside sp rs) : Scripted p H sp depth recs src cap code heap :=
  h.keep s fun r one => by
    obtain ⟨off, at_, fits⟩ := inside r one
    rw [at_]
    exact held.apart (off := off) h.source.2.2 fits

end BtcLean.Impl.ISA.RV64.Multisig
