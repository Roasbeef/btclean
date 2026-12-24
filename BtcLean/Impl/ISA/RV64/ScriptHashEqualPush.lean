import BtcLean.Impl.ISA.RV64.ExecuteEqualStore
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.ScriptHashEqualed
import BtcLean.Impl.ISA.RV64.ScriptHashPop

/-!
  # The push of the Boolean by OP_EQUAL on RV64

  Checked claims:
  * Every run from the common push site returns nil to the dispatcher.
  * The Boolean is then the top item, and other bytes in use are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {vm main g : Word}
  {d cost : Nat} {bit : Bool}

/-- Every run from the common push site returns with the Boolean on the stack. -/
theorem equalPush {heap : Memory} (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (slots : 168 ≤ a.top) (bound : d < 1003)
    (code : Linked p I m (btcdRV64OpcodeEqualBase, btcdRV64OpcodeEqual))
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (h : Popped p H a g I vm main d cost m heap) (cheap : cost ≤ H.charge 1)
    (object : bit = true → GoOwned p H a I (r 10) 1 heap ∧ ¬H.live m (r 10) ∧ heap (r 10) = 1)
    (top : r 2 = a.sp) (thread : r 27 = g) (len : r 5 = word bit.toNat)
    (next : ∀ t, t.pc = btcdRV64DispatchOpcodeBase + 1658 → t.regs 2 = a.sp + 120 →
      t.regs 27 = g → t.regs 10 = 0 ∧ t.regs 11 = 0 →
      Equaled p H a g I vm main (r 10) bit d m t.mem → Served p lib post t) :
    Served p lib post ⟨btcdRV64OpcodeEqualBase + 144, r, heap⟩ := by
  have zero : a.sp + word 0 = a.sp := BitVec.add_zero _
  have inner : 24 * d + 24 ≤ 24 * 1003 := by omega
  have slotAligned : (StackPush.slot main d).toNat % 8 = 0 := by
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have slotEngine : DisjointRead (StackPush.slot main d) 24 vm 440 :=
    apart.storeField (24 * d) 24 inner
  have slotI {b : Word} {k : Nat} (span : Span I b k) :
      DisjointRead (StackPush.slot main d) 24 b k :=
    DisjointRead.storeField (fun i hi => items.apart _ (span.2 i hi)) (24 * d) 24 inner
  have engineI {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  refine Served.block (equalRoom (sp := a.sp) (h.frame.mapped code.2.1 code.2.2) code.1 top
    (f.load (off := 160) (by omega) (by decide)) h.engine own.read align h.header bound
    (by decide)) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, sp1, g1, vm1, len1, main1, depth1, ptr1, mem1⟩
  dsimp only at at1 sp1 g1 vm1 len1 main1 depth1 ptr1 mem1
  subst pc m1
  refine Served.block (storeEqual (vm := vm) (main := main) (d := d)
    (h.frame.mapped code.2.1 code.2.2) code.1 (engineI code.2.1)
    (slotI code.2.1) own.write align (items.write.field (24 * d) 24 inner) slotAligned
    (engineI barrier.1) (slotI barrier.1) barrier.2.1
    ((h.frame.read barrier.1).trans barrier.2.2) vm1 main1 depth1) ?_
  rintro ⟨pc, r2, m2⟩ ⟨at2, sp2, g2, mem2⟩
  dsimp only at at2 sp2 g2 mem2
  rw [ptr1, len1, len] at mem2
  subst pc
  have count {b : Word} {k : Nat} (gap : DisjointRead vm 440 b k) :
      DisjointRead (vm + 296) 8 b k := gap.storeField 296 8 (by decide)
  have same {b : Word} {k : Nat} (far : DisjointRead (vm + 296) 8 b k)
      (gap : DisjointRead (StackPush.slot main d) 24 b k) : readLE m2 b k = readLE heap b k := by
    rw [mem2]
    exact StackPush.read far gap _ _ _ _
  have byte {x : Word} (far : 8 ≤ (x - (vm + 296)).toNat)
      (gap : 24 ≤ (x - StackPush.slot main d).toNat) : m2 x = heap x :=
    byte_of_read (same (at_byte far) (at_byte gap))
  have single {b x : Word} {n off k : Nat} (h : n ≤ (x - b).toNat) (fits : off + k ≤ n) :
      k ≤ (x - (b + BitVec.ofNat 64 off)).toNat := by
    simpa using (at_byte h).storeField off k fits 0 Nat.one_pos
  have spare {x : Word} (one : 440 ≤ (x - vm).toNat) (two : 24 * 1003 ≤ (x - main).toNat) :
      m2 x = heap x := byte (single one (by decide)) (single two inner)
  have words (k : Nat) (hk : k + 8 ≤ 168) :
      readLE m2 (a.sp + word k) 8 = readLE heap (a.sp + word k) 8 :=
    same (count (own.frame f (off := k) (l := 8) (by omega)).flip)
      ((items.frame f (off := k) (l := 8) (by omega)).flip.storeField (24 * d) 24 inner)
  have back := words 0 (by decide)
  rw [zero] at back
  obtain ⟨frame, grown⟩ := h.frame.quiet
    (fun x mine => spare (own.records mine) (items.records mine))
    fun x mem => spare (own.apart x mem) (items.apart x mem)
  have all := h.grown.trans grown
  have fields := StackPush.fields (slots := 1003) h.header slotEngine (r 10) (word bit.toNat)
    (word bit.toNat)
  rw [← mem2] at fields
  have access : DataAccess p.readable a.sp 8 := by
    have := f.load (off := 0) (by omega) (by decide)
    rwa [zero] at this
  refine Served.block (OpCheckSig.returns_arrive (leaveEqual (frame.mapped code.2.1 code.2.2)
    code.1 (sp2.trans sp1) (back.trans h.back) (by decide) access)) ?_
  rintro ⟨pc, r3, m3⟩ ⟨at3, sp3, g3, mem3, nil3, zero3⟩
  dsimp only at at3 sp3 g3 mem3 nil3 zero3
  subst pc m3
  refine next _ rfl sp3 (g3.trans (g2.trans (g1.trans thread))) ⟨nil3, zero3⟩ {
    frame := frame
    grown := ⟨all.live, all.room.trans (Nat.add_le_add_left cheap _)⟩
    object := fun yes => ?_
    header := fields.1
    item := fields.2
    link := (words 120 (by decide)).trans h.link
    rest := fun x safe far miss gap => (byte miss gap).trans (h.rest x safe far miss) }
  obtain ⟨mine, new, value⟩ := object yes
  have free : ∀ i, i < 1 → ¬H.live m (r 10 + word i) := fun i hi => by
    obtain rfl : i = 0 := by omega
    rwa [show r 10 + word 0 = r 10 from BitVec.add_zero _]
  have far : DisjointRead vm 440 (r 10) 1 := (own.miss free).flip
  have gap : DisjointRead main (24 * 1003) (r 10) 1 := (items.miss free).flip
  exact ⟨mine.after grown, new, (byte_of_read (same (count far)
    (gap.storeField (24 * d) 24 inner))).trans value⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
