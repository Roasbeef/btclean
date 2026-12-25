import BtcLean.Impl.ISA.RV64.ScriptHashCondition
import BtcLean.Impl.ISA.RV64.ScriptHashReplace

/-!
  # A true result passes CheckErrorCondition between two scripts on RV64

  Step calls CheckErrorCondition when a script ends and more scripts follow.
  The call pops the top item. This states the call for a caller with a Go
  frame.

  Checked claims:
  * If the top item is true, then every run returns nil, and the stack has one
    item less.
  * The call changes only that length and the unused stack.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {m : Memory}
  {r : Nat → Word} {vm main g buf icap link : Word} {d : Nat} {item : List UInt8}

private theorem popped_count {w link : Word} :
    readLE (popped m w vm link d) (vm + 296) 8 = word d := by
  rw [popped, Execute.poppedAt, Execute.nippedAt, BitVec.add_assoc vm,
    show (288 : Word) + 8 = 296 from rfl]
  exact Scan.read_eight ..

/-- The return of CheckErrorCondition for a true item. -/
structure BoolPopped (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm link : Word) (d : Nat) (m : Memory) (t : State) : Prop where
  /-- The caller continues. -/
  pc : t.pc = link
  /-- Its stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The error is nil. -/
  nil : t.regs 10 = 0
  /-- The frame of the caller. -/
  frame : GoFrame p H a g I m t.mem
  /-- No heap is spent. -/
  grown : H.Grown 0 m t.mem
  /-- Memory outside the stack area and the engine is unchanged. -/
  outer : ∀ x, a.Off x → 440 ≤ (x - vm).toNat → t.mem x = m x
  /-- The new depth of the stack. -/
  size : readLE t.mem (vm + word 296) 8 = word d
  /-- The other fields of the engine are unchanged. -/
  field : ∀ off k, off + k ≤ 440 → off + k ≤ 296 ∨ 304 ≤ off →
    readLE t.mem (vm + word off) k = readLE m (vm + word off) k
  /-- The frame of the caller is unchanged. -/
  slot : ∀ off, off + 8 ≤ a.top →
    readLE t.mem (a.sp + word off) 8 = readLE m (a.sp + word off) 8

/-- Every run of CheckErrorCondition with a true item on top returns nil. -/
theorem conditionRun (f : GoFrame p H a g I m m) (own : GoOwned p H a I vm 440 m)
    (align : vm.toNat % 8 = 0) (items : GoOwned p H a I main (24 * 1003) m)
    (mainAligned : main.toNat % 8 = 0) (deep : 208 ≤ a.depth)
    (check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition))
    (pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (ret : r 1 = link) (even : link &&& ~~~1 = link) (top : r 2 = a.sp) (thread : r 27 = g)
    (args : r 10 = vm ∧ r 11 = 0)
    (fields : readLE m (vm + 152) 8 = 2 ∧ readLE m (vm + 136) 8 = 2)
    (untapped : readLE m (vm + 424) 8 = 0) (bound : d + 1 ≤ 1000)
    (stack : SliceAt m (vm + 288) main (word (d + 1)) 1003)
    (last : SliceAt m (StackPush.slot main d) buf (word item.length) icap)
    (result : Span I buf item.length ∧ Span p.readable buf item.length)
    (view : ∀ j (hj : j < item.length), m (buf + word j) = item[j].toBitVec)
    (yes : Script.castToBool item = true) (limit : item.length < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase, r, m⟩
      (BoolPopped p H a g I vm link d m) := by
  have low := f.held.deep
  have base (k : Nat) (le : k ≤ a.depth) : (a.sp - word k).toNat = a.sp.toNat - k :=
    StackArea.below_nat (by omega)
  have down (k : Nat) : a.sp - word k + word k = a.sp := BitVec.sub_add_cancel _ _
  have aligned := f.aligned
  have code {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  have off {b : Word} {k : Nat} (span : Span I b k) : Span a.Off b k := span.mono f.off
  have under {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 208) 208 b k := belowFrame f.held span (by omega) (by omega)
  have low208 := f.held.low (k := 208) (n := 208) f.held.write (by omega) (by omega)
  have view208 := f.held.low (k := 208) (n := 208) f.held.read (by omega) (by omega)
  have align1 : (a.sp - word 208).toNat % 8 = 0 := by rw [base 208 (by omega)]; omega
  have rowFits : 24 * d + 24 ≤ 24 * 1003 := by omega
  have row := items.read.field (24 * d) 24 rowFits
  have rowOff := items.off.field (24 * d) 24 rowFits
  have rowAligned : (StackPush.slot main d).toNat % 8 = 0 := by
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have guard1 : (readLE m (r 27 + 16) 8).toNat < (a.sp - word 208 + 128).toNat := by
    rw [thread, BitVec.toNat_add, base 208 (by omega)]
    have := f.bound
    have := a.sp.isLt
    change _ < (a.sp.toNat - 208 + 128) % 2 ^ 64
    omega
  refine follow (conditionPop (w := a.sp - word 208) (d := d) (main := main) (buf := buf)
    (cap := icap) (item := item) check.2.2 check.1 (under (off check.2.1)) pop.2.2 pop.1
    (under (off pop.2.1)) nip.2.2 nip.1 (under (off nip.2.1)) low208 view208 align1
    (top.trans (down 208).symm) ?_ ?_ ?_ guard1 own.read own.write align (under own.off) args.1
    args.2 fields untapped bound stack row rowAligned (under rowOff) last result.2 limit
    (under (off result.1)) (code result.1) view) ?_
  · rw [base 208 (by omega)]
    have := a.sp.isLt
    omega
  · rw [thread]
    exact ⟨f.guard.1, f.guard.2.1⟩
  · rw [thread]
    exact under (off f.guard.2.2)
  rintro ⟨pc, r2, m2⟩ ⟨at2, sp2, g2, b10, b11, mem2⟩
  dsimp only at at2 sp2 g2 b10 b11 mem2
  subst pc
  rw [yes] at b10
  have keep2 {b : Word} {k : Nat} (frame : DisjointRead (a.sp - word 208) 208 b k)
      (length : DisjointRead (vm + 296) 8 b k) : readLE m2 b k = readLE m b k := by
    rw [mem2]
    exact popped_read frame length ..
  have saved2 : readLE m2 (a.sp - word 208 + 160) 8 = link := by
    rw [mem2, popped_link (under own.off), ret]
  have count2 : readLE m2 (vm + 296) 8 = word d := by rw [mem2, popped_count]
  have outer2 (x : Word) (away : a.Off x) (far : 440 ≤ (x - vm).toNat) : m2 x = m x := by
    have at_ {b : Word} {size : Nat} (h : size ≤ (x - b).toNat) : DisjointRead b size x 1 := by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using h
    have same := keep2 (at_ (f.held.off_low away (k := 208) (by omega) (by omega)))
      ((at_ far).storeField 296 8 (by decide))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  obtain ⟨f2, grown2⟩ := f.quiet
    (fun x mine => outer2 x (f.held.records x mine) (own.records mine))
    fun x mem => outer2 x (f.off x mem) (own.apart x mem)
  refine follow (conditionTrue (check.now f2) check.1 view208 align1 sp2 saved2 even
    (by simpa using b10) b11) ?_
  rintro ⟨pc, r3, m3⟩ ⟨at3, sp3, g3, c10, c11, mem3⟩
  dsimp only at at3 sp3 g3 c10 c11 mem3
  subst pc m3
  rw [show a.sp - word 208 + 208 = a.sp from down 208] at sp3
  refine ⟨_, .refl, rfl, sp3, g3.trans (g2.trans thread), c10, f2, grown2, outer2, count2,
    fun off k fits far => ?_, fun off fits => ?_⟩
  · refine keep2 (under (own.off.field off k fits)) fun i hi => ?_
    have := own.read.1
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, show BitVec.toNat (296 : Word) = 296 from rfl]
    omega
  refine keep2 (fun i hi => ?_) ((own.frame f fits).flip.storeField 296 8 (by decide))
  have := (f.held.base f.held.read).1
  rw [BitVec.toNat_sub, base 208 (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.ScriptHash
