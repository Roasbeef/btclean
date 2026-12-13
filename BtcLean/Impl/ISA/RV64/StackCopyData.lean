import BtcLean.Impl.ISA.RV64.StackCopyEntry

/-!
  # Copying an empty vector into a new RV64 stack element

  The copy constructor compares the source cursors after clearing
  the new header. Equal cursors bypass the payload allocation. Empty
  source and destination ranges bypass both relocation loops.

  Checked claims:
  * The allocation link leads to the canary check without another call.
  * The new element is empty and the stack has size and capacity one.
  * Only the stack header and the fresh element change.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard a fresh : Word}

private theorem writeWord {v pc : Word} {post : State → Prop}
    (ex : TextAccess p base coreRV64StackCopy.size)
    (ok : DataAccess p.writable a 8)
    (mapped : Text.Mapped base coreRV64StackCopy m)
    (run : Text.Mapped base coreRV64StackCopy (store64 m a v) →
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

private def clear (m : Memory) (fresh : Word) : Memory :=
  let init := store64 (store64 (store64 m (fresh + 0) 0) (fresh + 8) 0) (fresh + 16) 0
  store64 (store64 (store64 init (fresh + 0) 0) (fresh + 16) 0) (fresh + 8) 0

private def install (m : Memory) (stack fresh : Word) : Memory :=
  store64 (store64 (store64 m (stack + 16) (fresh + 24)) (stack + 0) fresh)
    (stack + 8) (fresh + 24)

/-- The helper initializes the fresh element and sets the three stack pointers. -/
def result (m : Memory) (stack fresh : Word) : Memory :=
  install (clear m fresh) stack fresh

set_option maxHeartbeats 2200000 in
-- The copy constructor writes its initial values and then the empty range.
/-- Copying an empty vector reaches the guard check with a one-element
stack and no payload allocation. -/
theorem insert (mapped : Text.Mapped base coreRV64StackCopy m)
    (stackWrite : Span p.writable (r 10) 24) (sa : (r 10).toNat % 8 = 0)
    (source : Span p.readable (r 12) 24) (va : (r 12).toNat % 8 = 0)
    (space : Span p.writable fresh 24) (fa : fresh.toNat % 8 = 0)
    (input : readLE m (r 12 + 8) 8 = readLE m (r 12) 8)
    (held : Across sp guard r regs) (ptr : regs 10 = fresh)
    (ex : TextAccess p base coreRV64StackCopy.size) :
    CheckedArrives p ⟨base + 446, regs, m⟩ (fun t =>
      t.pc = base + 378 ∧ Kept sp guard r t.regs ∧ t.mem = result m (r 10) fresh) := by
  obtain ⟨keep, last, cap, old, dst, point, offset, src⟩ := held
  rv_block mapped
  rv_block mapped
  rw [src, offset, ptr, show 0 + fresh = fresh from BitVec.zero_add _]
  refine ⟨Spend.rvSlot source va (by decide) (by decide) (by decide), first source va, ?_⟩
  rw [input]
  iterate 3 fieldWrite ex space fa
  rw [ite_eq_left (by simp)]
  rename_i cleared
  rv_block cleared
  iterate 2 fieldWrite ex space fa
  rename_i empty
  rv_block empty
  fieldWrite ex space fa
  rw [old, point, ite_eq_left (by decide)]
  rename_i ready
  rv_block ready
  rv_block ready
  rw [last, point, ite_eq_left (by decide)]
  rv_block ready
  rw [old, ite_eq_left (by decide)]
  rv_block ready
  rw [cap]
  iterate 2
    rw [dst]
    fieldWrite ex stackWrite sa
  rw [dst]
  refine ⟨Spend.rvSlot stackWrite sa (by decide) (by decide) (by decide),
    _, .refl, rfl, keep, ?_⟩
  simp only [result, install, clear, show fresh + 0 = fresh from BitVec.add_zero _,
    show r 10 + 0 = r 10 from BitVec.add_zero _]
  rw [BitVec.add_comm _ fresh]
  rfl

private theorem clear_frame (m : Memory) (fresh : Word) :
    Framed m (clear m fresh) fresh 24 := by
  unfold clear
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem install_frame (m : Memory) (stack fresh : Word) :
    Framed m (install m stack fresh) stack 24 := by
  unfold install
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem cleared (m : Memory) (fresh : Word) :
    Output.Header (clear m fresh) fresh 0 0 0 := by
  unfold clear Output.Header
  conv => lhs; arg 1; arg 2; rw [← show fresh + 0 = fresh from BitVec.add_zero _]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]

private theorem installed (m : Memory) (stack fresh : Word) :
    Output.Header (install m stack fresh) stack fresh (fresh + 24) (fresh + 24) := by
  unfold install Output.Header
  conv => lhs; arg 1; arg 2; rw [← show stack + 0 = stack from BitVec.add_zero _]
  simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight, true_and]

/-- The new stack owns a single element with no backing storage. -/
theorem headers {stack : Word} (room : DisjointRead stack 24 fresh 24) (m : Memory) :
    let out := result m stack fresh
    Output.Header out fresh 0 0 0 ∧ Output.Header out stack fresh (fresh + 24) (fresh + 24) :=
  ⟨(cleared m fresh).after (fun i hi =>
    install_frame _ stack fresh _ _ (room.field i 8 hi)), installed ..⟩

/-- The writes preserve all reads outside the two affected headers. -/
theorem result_read {stack : Word} {n : Nat}
    (outside : DisjointRead stack 24 a n) (unused : DisjointRead fresh 24 a n) (m : Memory) :
    readLE (result m stack fresh) a n = readLE m a n := by
  unfold result
  rw [install_frame _ _ _ _ _ outside, clear_frame _ _ _ _ unused]

end BtcLean.Impl.ISA.RV64.StackCopy
