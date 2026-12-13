import BtcLean.Impl.ISA.RV64.StackMoveEntry
import BtcLean.Impl.ISA.Core.Install

/-!
  # Moving the first item onto the RV64 interpreter stack

  The allocation contains space for one three-pointer vector. Moving
  the value copies the header and clears the source without copying the
  payload. The old stack has no backing allocation to release.

  Checked claims:
  * The linked continuation reaches the guard after the nine stores.
  * The destination takes the old pointers and the source is empty.
  * Reads outside the three headers retain their original values.
-/

namespace BtcLean.Impl.ISA.RV64.StackMove

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard a buf finish limit fresh : Word}

private theorem writeWord {v pc : Word} {post : State → Prop}
    (ex : TextAccess p base coreRV64StackMove.size)
    (ok : DataAccess p.writable a 8)
    (mapped : Text.Mapped base coreRV64StackMove m)
    (run : Text.Mapped base coreRV64StackMove (store64 m a v) →
      CheckedArrives p ⟨pc, regs, store64 m a v⟩ post) :
    DataAccess p.writable a 8 ∧ CheckedArrives p ⟨pc, regs, store64 m a v⟩ post := by
  refine ⟨ok, run ?_⟩
  intro i hi
  exact (ok.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m v).trans (mapped i hi)

private theorem first {allow : Word → Prop}
    (h : Span allow a 24) (aligned : a.toNat % 8 = 0) :
    DataAccess allow a 8 := by
  exact ⟨aligned, by simpa using h.field 0 8 (by decide)⟩

local macro "fieldWrite " ex:ident access:ident aligned:ident : tactic =>
  `(tactic|
    (apply writeWord $ex
     · first
       | exact Spend.rvSlot $access $aligned (by decide) (by decide) (by decide)
       | exact first $access $aligned
     · assumption
     intro now
     rv_block now))

private def copy (m : Memory) (fresh buf finish limit : Word) : Memory :=
  store64 (store64 (store64 m (fresh + 8) finish) (fresh + 0#64) buf) (fresh + 16) limit

private def clear (m : Memory) (src : Word) : Memory :=
  store64 (store64 (store64 m (src + 16) 0) (src + 8) 0) (src + 0#64) 0

/-- The two groups of stores that transfer ownership to the new stack element. -/
def transfer (m : Memory) (fresh src buf finish limit : Word) : Memory :=
  clear (copy m fresh buf finish limit) src

set_option maxHeartbeats 1800000 in
-- Check the reloads and all nine stores from the allocation link to the guard.
/-- Starting from the allocation link, the linked stores move the vector
and install a single 24-byte element in the previously empty stack. -/
theorem insert (mapped : Text.Mapped base coreRV64StackMove m)
    (room : Span p.readable sp 112) (aligned : sp.toNat % 8 = 0)
    (stack : Span p.readable (r 10) 24) (stackWrite : Span p.writable (r 10) 24)
    (sa : (r 10).toNat % 8 = 0)
    (source : Span p.readable (r 11) 24) (sourceWrite : Span p.writable (r 11) 24)
    (va : (r 11).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (input : Output.Header m (r 11) buf finish limit)
    (saved : readLE m (sp + 8) 8 = r 11)
    (held : Across sp guard r regs) (ptr : regs 10 = fresh)
    (ex : TextAccess p base coreRV64StackMove.size) :
    CheckedArrives p ⟨base + 314, regs, m⟩ (fun t =>
      t.pc = base + 76 ∧ Kept sp guard r t.regs ∧
      t.mem = Output.install (transfer m fresh (r 11) buf finish limit) (r 10) fresh 24) := by
  obtain ⟨keep, last, dst, old, cap, size⟩ := held
  rv_block mapped
  rw [dst, keep.1]
  refine ⟨Spend.rvSlot stack sa (by decide) (by decide) (by decide),
    Spend.rvSlot room aligned (by decide) (by decide) (by decide), ?_⟩
  rw [saved, ptr, cap]
  rv_block mapped
  refine ⟨Spend.rvSlot source va (by decide) (by decide) (by decide),
    Spend.rvSlot source va (by decide) (by decide) (by decide), first source va, ?_⟩
  rw [input.1, input.2.1, input.2.2, size, show fresh + 0 = fresh from BitVec.add_zero _]
  iterate 3 fieldWrite ex space fa
  iterate 3 fieldWrite ex sourceWrite va
  rw [last, old, ite_eq_left (by decide)]
  rename_i cleared
  rv_block cleared
  rw [old, ite_eq_left (by decide)]
  rv_block cleared
  iterate 3
    rw [dst]
    fieldWrite ex stackWrite sa
  refine ⟨_, .refl, rfl, ?_, ?_⟩
  · exact keep
  · rw [BitVec.add_comm 24 fresh]
    simp only [transfer, clear, copy, BitVec.add_zero]
    rfl

private theorem copy_frame (m : Memory) (fresh buf finish limit : Word) :
    Framed m (copy m fresh buf finish limit) fresh 24 := by
  unfold copy
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem clear_frame (m : Memory) (src : Word) :
    Framed m (clear m src) src 24 := by
  unfold clear
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem copied (m : Memory) (fresh buf finish limit : Word) :
    Output.Header (copy m fresh buf finish limit) fresh buf finish limit := by
  unfold copy Output.Header
  conv => lhs; arg 1; arg 2; rw [← BitVec.add_zero fresh]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]

private theorem cleared (m : Memory) (src : Word) : Output.Header (clear m src) src 0 0 0 := by
  unfold clear Output.Header
  conv => lhs; arg 1; arg 2; rw [← BitVec.add_zero src]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]

/-- The memory after the transfer and the stack header update. -/
def result (m : Memory) (stack src fresh buf finish limit : Word) : Memory :=
  Output.install (transfer m fresh src buf finish limit) stack fresh 24

/-- For disjoint headers, the source is cleared and the stack holds exactly
one vector with the original buffer, finish and capacity pointers. -/
theorem headers {stack src : Word} (distinct : DisjointRead stack 24 src 24)
    (room : DisjointRead stack 24 fresh 24) (apart : DisjointRead src 24 fresh 24)
    (m : Memory) (buf finish limit : Word) :
    let out := result m stack src fresh buf finish limit
    Output.Header out src 0 0 0 ∧ Output.Header out fresh buf finish limit ∧
      Output.Header out stack fresh (fresh + 24) (fresh + 24) := by
  let tmp := copy m fresh buf finish limit
  let moved := transfer m fresh src buf finish limit
  have install := Output.install_frame moved stack fresh 24
  have srcEmpty := cleared tmp src
  have dst := (copied m fresh buf finish limit).after (out := moved)
    (fun i hi => clear_frame tmp src _ _ (apart.field i 8 hi))
  exact ⟨srcEmpty.after (fun i hi => install _ _ (distinct.field i 8 hi)),
    dst.after (fun i hi => install _ _ (room.field i 8 hi)), Output.install_header ..⟩

/-- The nine writes preserve all reads outside the three headers. -/
theorem result_read {stack src : Word} {n : Nat}
    (outside : DisjointRead stack 24 a n) (away : DisjointRead src 24 a n)
    (unused : DisjointRead fresh 24 a n) (m : Memory) (buf finish limit : Word) :
    readLE (result m stack src fresh buf finish limit) a n = readLE m a n := by
  unfold result transfer
  rw [Output.install_frame _ _ _ _ _ _ outside, clear_frame _ _ _ _ away,
    copy_frame _ _ _ _ _ _ _ unused]

end BtcLean.Impl.ISA.RV64.StackMove
