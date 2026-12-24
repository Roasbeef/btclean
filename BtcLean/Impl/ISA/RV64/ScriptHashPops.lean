import BtcLean.Impl.ISA.RV64.ExecuteEqualEnter
import BtcLean.Impl.ISA.RV64.ExecuteEqualInvoke
import BtcLean.Impl.ISA.RV64.ExecuteEqualObject
import BtcLean.Impl.ISA.RV64.ExecuteEqualStore
import BtcLean.Impl.ISA.RV64.ExecuteMemEqual
import BtcLean.Impl.ISA.RV64.ExecutePopTop
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.ScriptHashPop
import BtcLean.Impl.ISA.RV64.ScriptHashRestoreRun

/-!
  # The pops of OP_EQUAL in the locking script of a P2SH output on RV64

  Checked claims:
  * Every run of the handler reaches the comparison with both operands.
  * The stack is two items shorter, and other bytes in use are unchanged.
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
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {vm main left right lcap rcap g : Word}
  {d e : Nat}

/-- Every run of the handler reaches the comparison with both operands. -/
theorem popsRun (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 136 ≤ a.depth) (slots : 168 ≤ a.top)
    (code : Linked p I m (btcdRV64OpcodeEqualBase, btcdRV64OpcodeEqual))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (link : r 1 = btcdRV64DispatchOpcodeBase + 1658) (top : r 2 = a.sp + 120) (thread : r 27 = g)
    (receiver : r 14 = vm) (bound : d + 2 ≤ 1000)
    (header : SliceAt m (vm + 288) main (word (d + 2)) 1003)
    (second : SliceAt m (StackPush.slot main (d + 1)) right 20 rcap)
    (first : SliceAt m (StackPush.slot main d) left 20 lcap)
    (next : ∀ r' heap, r' 2 = a.sp → r' 27 = g → r' 10 = left → r' 11 = 20 → r' 13 = 0 →
      Popped p H a g I vm main d 0 m heap → readLE heap (a.sp + 80) 8 = 20 →
      readLE heap (a.sp + 104) 8 = right → Served p lib post
      ⟨btcdRV64OpcodeEqualBase + 82, r', heap⟩) :
    Served p lib post ⟨btcdRV64OpcodeEqualBase, r, m⟩ := by
  have low := f.held.deep
  have zero : a.sp + word 0 = a.sp := BitVec.add_zero _
  have area : Span p.writable a.sp 168 := by
    have := f.held.high (off := 0) (n := 168) f.held.write (by omega)
    rwa [zero] at this
  have enter : (readLE m (r 27 + 16) 8).toNat < (a.sp + 120).toNat := by
    have := f.bound
    have := area.1
    rw [thread, BitVec.toNat_add]
    change _ < (a.sp.toNat + 120) % 2 ^ 64
    omega
  have low168 {b : Word} {k : Nat} (span : Span a.Off b k) : DisjointRead a.sp 168 b k := by
    rw [← zero]
    exact f.held.apart span (by omega)
  have offArea {x : Word} (far : 304 ≤ (x - (a.sp - word 136)).toNat) :
      DisjointRead a.sp 168 x 1 := by
    have gap : DisjointRead (a.sp - word 136) 304 x 1 := fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using far
    have := gap.storeField 136 168 (by decide)
    rwa [show a.sp - word 136 + BitVec.ofNat 64 136 = a.sp from BitVec.sub_add_cancel _ _] at this
  -- The entry and the first pop.
  refine Served.block (enterEqual (sp := a.sp) (vm := vm) code.2.2 code.1
    (f.text code.2.1 (by omega)) area f.aligned top
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩) enter receiver
    ⟨Nat.mod_one _, by simpa using own.read.field 0 1 (by decide)⟩) ?_
  rintro ⟨pc, r1, m1⟩ ⟨at1, link1, sp1, g1, a1, b1, mem1⟩
  dsimp only at at1 link1 sp1 g1 a1 b1 mem1
  subst pc
  have frame1 : Framed m m1 a.sp 168 := by
    rw [mem1]
    exact Framed.write (by decide) (Framed.write (by decide)
      (Framed.write (by decide) fun _ _ _ => rfl))
  have engine1 (o : Nat) (ho : o + 8 ≤ 440) :
      readLE m1 (vm + word o) 8 = readLE m (vm + word o) 8 :=
    frame1 _ _ (low168 (own.off.field o 8 ho))
  have back1 : readLE m1 (a.sp + 0) 8 = btcdRV64DispatchOpcodeBase + 1658 := by
    rw [mem1, link]
    simp (disch := decide) only [equalSpills, DisjointRead.read_field, Scan.read_eight]
  have saved1 : readLE m1 (a.sp + 160) 8 = vm ∧ readLE m1 (a.sp + 112) 8 = vm + 288 := by
    rw [mem1]
    simp (disch := decide) only [equalSpills, DisjointRead.read_field, Scan.read_eight, true_and]
  have link1' : readLE m1 (a.sp + word 120) 8 = readLE m (a.sp + word 120) 8 := by
    rw [mem1, word]
    simp (disch := decide) only [equalSpills, DisjointRead.read_field]
  have start : Popped p H a g I vm main (d + 2) 0 m m1 := by
    refine .of f own deep slots (fun x far _ => byte_of_read (frame1 _ _ (offArea far))) ?_
      (by simpa using back1) saved1.1 link1'
    obtain ⟨h0, h1, h2⟩ := header
    simp only [SliceAt, BitVec.add_assoc] at h0 h1 h2 ⊢
    exact ⟨(engine1 288 (by decide)).trans h0, (engine1 296 (by decide)).trans h1,
      (engine1 304 (by decide)).trans h2⟩
  refine popStep f own align items mainAligned apart deep slots nip (by omega) start second
    (by rw [link1]; decide) sp1 (g1.trans thread) a1 b1 ?_
  intro r2 m2 sp2 g2 a2 b2 d2 one words2
  rw [link1]
  -- The operands are saved for the comparison.
  refine Served.block (secondNip (sp := a.sp) (vm := vm)
    (one.frame.mapped code.2.1 code.2.2) code.1
    (f.text code.2.1 (by omega)) (by simpa using area.field 0 120 (by decide)) f.aligned sp2 d2
    (f.load (off := 112) (by omega) (by decide))
    ((words2 112 (by decide)).trans saved1.2)) ?_
  rintro ⟨pc, r3, m3⟩ ⟨at3, link3, sp3, g3, a3, b3, mem3⟩
  dsimp only at at3 link3 sp3 g3 a3 b3 mem3
  rw [a2, b2] at mem3
  subst pc
  have frame3 : Framed m2 m3 a.sp 168 := by
    rw [mem3]
    exact Framed.write (by decide) (Framed.write (by decide) fun _ _ _ => rfl)
  have saved3 : readLE m3 (a.sp + 80) 8 = 20 ∧ readLE m3 (a.sp + 104) 8 = right := by
    rw [mem3]
    simp (disch := decide) only [equalSaved, DisjointRead.read_field, Scan.read_eight, true_and]
  have keep3 : readLE m3 (a.sp + 0) 8 = readLE m2 (a.sp + 0) 8 ∧
      readLE m3 (a.sp + 160) 8 = readLE m2 (a.sp + 160) 8 ∧
      readLE m3 (a.sp + word 120) 8 = readLE m2 (a.sp + word 120) 8 := by
    rw [mem3, word]
    simp (disch := decide) only [equalSaved, DisjointRead.read_field, true_and]
  have engine3 (o : Nat) (ho : o + 8 ≤ 440) :
      readLE m3 (vm + word o) 8 = readLE m2 (vm + word o) 8 :=
    frame3 _ _ (low168 (own.off.field o 8 ho))
  rw [show a.sp + 0 = a.sp from BitVec.add_zero _] at keep3
  have two : Popped p H a g I vm main (d + 1) 0 m m3 := by
    obtain ⟨frame, grown⟩ := one.frame.quiet
      (fun x mine => byte_of_read (frame3 x 1 (offArea (f.held.off_low
        (f.held.records x mine) deep (by omega)))))
      fun x mem => byte_of_read (frame3 x 1 (offArea (f.held.off_low (f.off x mem) deep
        (by omega))))
    refine ⟨frame, one.grown.trans grown, ?_, keep3.1.trans one.back, keep3.2.1.trans one.engine,
      keep3.2.2.trans one.link, fun x safe far miss =>
        (byte_of_read (frame3 _ _ (offArea far))).trans (one.rest x safe far miss)⟩
    obtain ⟨h0, h1, h2⟩ := one.header
    simp only [SliceAt, BitVec.add_assoc] at h0 h1 h2 ⊢
    exact ⟨(engine3 288 (by decide)).trans h0, (engine3 296 (by decide)).trans h1,
      (engine3 304 (by decide)).trans h2⟩
  -- The second pop.
  refine popStep f own align items mainAligned apart deep slots nip (by omega) two first
    (by rw [link3]; decide) sp3 (g3.trans g2) a3 b3 ?_
  intro r4 m4 sp4 g4 a4 b4 d4 last words4
  rw [link3]
  exact next r4 m4 sp4 g4 a4 b4 d4 last ((words4 80 (by decide)).trans saved3.1)
    ((words4 104 (by decide)).trans saved3.2)

end BtcLean.Impl.ISA.RV64.ScriptHash
