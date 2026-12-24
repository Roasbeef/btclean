import BtcLean.Impl.ISA.HeapScript
import BtcLean.Impl.ISA.X86.CheckSigCopyLoop
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.Direction

/-!
  # A short script code in x86-64 EvalChecksig

  The helper copies the script code into an object of its own. Up to 28
  bytes fit inside the object. The empty script skips the byte loop.

  Checked claims:
  * The object at +48 holds the script code when +504 is reached.
  * Only the object and the signature version below it have changed.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs data : Word} {n : Nat}

/-- The slots written before the copy: the stack below the frame, three
spilled registers, the version and the script object. -/
def copySpots : List (Word × Nat) := [(18446744073709486080, 65536), (8, 72)]

/-- A script code of up to 28 bytes is copied into the object. -/
theorem copyInline (code : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (first : r 2 = data) (last : r 1 = data + word n) (small : n ≤ 28)
    (read : UserSpan p.readable data n)
    (apart : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 data n) :
    CheckedArrives p ⟨here + 352, r, f, m, fs⟩ (fun t =>
      t.pc = here + 504 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      Changes (spots sp copySpots) m t.mem ∧
      readLE t.mem (sp + 76#64) 4 = word n ∧
      readLE t.mem (sp + 44#64) 4 = ((r 3).truncate 32).zeroExtend 64 ∧
      ShaReply.argument t.mem (sp + 48#64) (word n) = ShaReply.argument m data (word n)) := by
  have linked := code
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n) (by omega)
  have direct := Counts.inline (n := n) (by omega)
  x86_walk code ex room [top, first, last, Counts.distance, low, value, direct, small,
    Counts.low28, decide_true, ↓reduceIte]
  have zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · have same : (data + word 0 == data) = true := by simp [word]
    simp only [same, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply, top], ?_, ?_, ?_, ?_, ?_⟩
    · simp [calleeSaved, put_apply]
    · unfold copySpots; spot_changes
    · x86_norm [low]
    · x86_norm [put_apply]
    · simp [ShaReply.argument, word]
  · have differ := Counts.differ data pos (by omega)
    simp only [differ, Bool.false_eq_true, ↓reduceIte, zero]
    x86_block code 488
    x86_norm [zero]
    generalize eq : storeLE 4 _ (sp + 76#64) (word n) = heap
    have keep : Changes (spots sp copySpots) m heap := by
      rw [← eq]; unfold copySpots; spot_changes
    have size : readLE heap (sp + 76#64) 4 = word n := by
      rw [← eq]; x86_norm [low]
    have kind : readLE heap (sp + 44#64) 4 = ((r 3).truncate 32).zeroExtend 64 := by
      rw [← eq]; x86_norm [low]
    clear eq code
    have code := linked.changes keep (room.spots (by decide))
    have away : StackBlock.Away (18446744073709486080, 65720) sp data n := by
      rwa [BitVec.sub_eq_add_neg] at apart
    have same : ShaReply.argument heap data (word n) = ShaReply.argument m data (word n) :=
      keep.argument (value.symm ▸ away.clear (by decide))
    have slot : DisjointRead (sp + 48#64) n data n := by
      have := away.storeField 65584 n (by omega)
      rwa [BitVec.add_assoc] at this
    have own : UserSpan p.writable (sp + 48#64) n := by
      simpa using (room.store 48#64 28 (by decide)).field 0 n (by omega)
    refine ArrivesWith.mono (mode := some p) (copyLoop code (data := data)
      (slot := sp + 48#64) (n := n) (by rfl) (by rfl) (by rfl) (by rfl) pos (by omega)
      read own slot) ?_
    rintro t ⟨pc, tls, copied, kept⟩
    have inner : Changes (spots sp [(48, 28)]) heap t.mem :=
      copied.changes.parts fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        refine ⟨(sp + 48#64, 28), by simp [spots], ?_⟩
        intro x hit
        exact lt_of_lt_of_le hit small
    refine ⟨pc, tls,
      (kept 4 (by simp)).trans ?_, fun j mem => (kept j (List.mem_cons_of_mem _ mem)).trans ?_,
      keep.trans (StackBlock.spots_cover inner (by decide)), ?_, ?_, ?_⟩
    · simp [put_apply, top]
    · revert j; simp [calleeSaved, put_apply]
    · exact (inner.read (StackBlock.clearSpot sp _ _ (by decide))).trans size
    · exact (inner.read (StackBlock.clearSpot sp _ _ (by decide))).trans kind
    · exact (copied.argument (by omega)).trans same

end BtcLean.Impl.ISA.X86.CheckSig
