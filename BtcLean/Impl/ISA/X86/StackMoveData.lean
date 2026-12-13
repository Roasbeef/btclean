import BtcLean.Impl.ISA.X86.StackMoveEntry
import BtcLean.Impl.ISA.Core.Install

/-!
  # Moving the first vector onto the x86-64 interpreter stack

  Core reads two consecutive pointers with MOVDQU and the capacity
  with a normal load. It clears the source capacity before copying
  the three words, then clears the remaining two source pointers.

  Checked claims:
  * The allocation continuation installs the first vector and reaches
    the canary check without calling delete.
  * The source header is empty and the new element owns its former
    pointers. Reads outside the three headers remain unchanged.
-/

namespace BtcLean.Impl.ISA.X86.StackMove

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m : Memory}
  {base sp fs fresh buf finish limit a : Word}

private def pair (m : Memory) (dst lo hi : Word) : Memory :=
  storeLE 8 (storeLE 8 m (dst + 0#64) lo) (dst + 8) hi

private def fill (m : Memory) (dst lo hi cap : Word) : Memory :=
  pair (storeLE 8 m (dst + 16) cap) dst lo hi

/-- Transfer the three pointers to the new element and reset the source. -/
def transfer (m : Memory) (fresh src buf finish limit : Word) : Memory :=
  pair (fill (storeLE 8 m (src + 16) 0) fresh buf finish limit) src 0 0

/-- The stack acquires exactly one vector with no room left. -/
def result (m : Memory) (stack src fresh buf finish limit : Word) : Memory :=
  Output.install (transfer m fresh src buf finish limit) stack fresh 24

private theorem pair_frame (m : Memory) (dst lo hi : Word) :
    Framed m (pair m dst lo hi) dst 16 := by
  unfold pair
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem fill_frame (m : Memory) (dst lo hi cap : Word) :
    Framed m (fill m dst lo hi cap) dst 24 := by
  unfold fill pair
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem paired (m : Memory) (dst lo hi cap : Word) (endPtr : readLE m (dst + 16) 8 = cap) :
    Output.Header (pair m dst lo hi) dst lo hi cap := by
  unfold pair Output.Header
  conv => lhs; arg 1; arg 2; rw [← BitVec.add_zero dst]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, endPtr, true_and]

/-- The moved-from header has three null pointers, the fresh element
has the original pointers and the stack has length and capacity one. -/
theorem headers {stack src : Word} (distinct : DisjointRead stack 24 src 24)
    (room : DisjointRead stack 24 fresh 24) (apart : DisjointRead src 24 fresh 24)
    (m : Memory) (buf finish limit : Word) :
    let out := result m stack src fresh buf finish limit
    Output.Header out src 0 0 0 ∧ Output.Header out fresh buf finish limit ∧
      Output.Header out stack fresh (fresh + 24) (fresh + 24) := by
  let first := storeLE 8 m (src + 16) 0
  let copied := fill first fresh buf finish limit
  let moved := transfer m fresh src buf finish limit
  have cap : readLE copied (src + 16) 8 = 0 :=
    (fill_frame _ _ _ _ _ _ _ (apart.flip.field 16 8 (by decide))).trans (Scan.read_eight ..)
  have cleared : Output.Header moved src 0 0 0 := paired copied src 0 0 0 cap
  have elem : Output.Header copied fresh buf finish limit :=
    paired _ _ _ _ _ (Scan.read_eight ..)
  have same : Output.Header moved fresh buf finish limit :=
    VectorFrame.header (pair_frame copied src 0 0) (Output.narrow apart (by decide)) elem
  have install := Output.install_frame moved stack fresh 24
  exact ⟨VectorFrame.header install distinct cleared, VectorFrame.header install room same,
    Output.install_header ..⟩

/-- The nine writes change only the source, destination and stack headers. -/
theorem result_read {stack src : Word} {n : Nat}
    (outside : DisjointRead stack 24 a n) (away : DisjointRead src 24 a n)
    (unused : DisjointRead fresh 24 a n) (m : Memory) (buf finish limit : Word) :
    readLE (result m stack src fresh buf finish limit) a n = readLE m a n := by
  unfold result transfer
  rw [Output.install_frame _ _ _ _ _ _ outside, pair_frame _ _ _ _ _ _
    (Output.narrow away (by decide)), fill_frame _ _ _ _ _ _ _ unused]
  exact (away.storeField 16 8 (by decide)).read_store _ _

private theorem first {permit : Word → Prop} {a : Word} {n : Nat}
    (h : UserSpan permit a 24) (bound : n ≤ 24) : UserSpan permit a n := by
  simpa using h.field 0 n (by omega)

private theorem mapPair {a lo hi : Word}
    (mapped : Mapped base coreAMD64StackMove m)
    (ex : UserSpan p.executable base coreAMD64StackMove.size)
    (write : UserSpan p.writable a 24) :
    Mapped base coreAMD64StackMove (storeLE 8 (storeLE 8 m a lo) (a + 8) hi) :=
  Eval.mapStore (Eval.mapStore mapped ex (first write (by decide))) ex
    (Spend.xSlot write (by decide))

set_option maxHeartbeats 1500000 in
-- Check all the stores between the allocator return and the guard check.
/-- After allocation the linked continuation skips relocation and delete
for the null stack, transfers the source and installs the stack header. -/
theorem insert (mapped : Mapped base coreAMD64StackMove m)
    (stack : regs 4 = sp + 8) (pending : Pending r regs)
    (slot : readLE m (sp + 16#64) 8 = 0) (ptr : regs 0 = fresh)
    (access : UserSpan p.readable sp 96)
    (vec : UserSpan p.readable (r 7) 24) (output : UserSpan p.writable (r 7) 24)
    (source : UserSpan p.readable (r 6) 24) (clear : UserSpan p.writable (r 6) 24)
    (dest : UserSpan p.writable fresh 24)
    (item : Output.Header m (r 6) buf finish limit)
    (ex : UserSpan p.executable base coreAMD64StackMove.size) :
    CheckedArrives p ⟨base + 400, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 90 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 8 ∧
      t.mem = result m (r 7) (r 6) fresh buf finish limit) := by
  obtain ⟨src, dst, old, left, cap⟩ := pending
  obtain ⟨beginPtr, endPtr, last⟩ := item
  x86_block mapped
  simp only [stack, dst, cap, ptr, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot vec (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [slot]
  x86_block mapped
  simp only [src, zeroAdd, addZero]
  have tailSrc := Spend.xSlot (off := 16#64) (n := 8) clear (by decide)
  have tailDst := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨first source (by decide), Spend.xSlot source (by decide), tailSrc, ?_⟩
  rw [beginPtr, endPtr, last]
  have a := Eval.mapStore (v := 0) mapped ex tailSrc
  x86_block a
  simp only [zeroAdd]
  refine ⟨tailDst, ?_⟩
  have b := Eval.mapStore (v := limit) a ex tailDst
  x86_block b
  simp only [zeroAdd, addZero]
  refine ⟨first dest (by decide), ?_⟩
  have c := mapPair (lo := buf) (hi := finish) b ex dest
  x86_block c
  simp only [src, zeroAdd, addZero]
  refine ⟨first clear (by decide), ?_⟩
  have d := mapPair (lo := 0) (hi := 0) c ex clear
  x86_block d
  rw [old, left, ite_eq_left (by decide)]
  x86_block d
  rw [left, ite_eq_left (by decide)]
  x86_block d
  simp only [dst, zeroAdd, addZero]
  have head := first (n := 8) output (by decide)
  have middle := Spend.xSlot (off := 8#64) (n := 8) output (by decide)
  have back := Spend.xSlot (off := 16#64) (n := 8) output (by decide)
  refine ⟨head, ?_⟩
  have e := Eval.mapStore (v := fresh) d ex head
  x86_block e
  simp only [dst, zeroAdd]
  refine ⟨middle, ?_⟩
  have g := Eval.mapStore (v := fresh + 24) e ex middle
  x86_block g
  simp only [dst, zeroAdd]
  rw [BitVec.add_comm 24 fresh]
  refine ⟨back, ?_⟩
  have h := Eval.mapStore (v := fresh + 24) g ex back
  x86_block h
  have bound : 90 < coreAMD64StackMove.size := by decide +kernel
  refine ⟨(ex.2 90 bound).1, _, .refl, rfl, rfl, ?_, ?_⟩
  · exact stack
  · simp only [result, transfer, fill, pair, BitVec.add_zero]
    rfl

end BtcLean.Impl.ISA.X86.StackMove
