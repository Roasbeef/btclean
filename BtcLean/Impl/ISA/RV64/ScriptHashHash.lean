import BtcLean.Impl.ISA.RV64.ExecuteHashInvoke
import BtcLean.Impl.ISA.RV64.ExecuteHashLeave
import BtcLean.Impl.ISA.RV64.ExecuteHashObject
import BtcLean.Impl.ISA.RV64.ExecuteHashPop
import BtcLean.Impl.ISA.RV64.ExecuteHashRoom
import BtcLean.Impl.ISA.RV64.ExecuteHashSaved
import BtcLean.Impl.ISA.RV64.ExecuteHashStore
import BtcLean.Impl.ISA.RV64.Hash160
import BtcLean.Impl.ISA.RV64.HashObject
import BtcLean.Impl.ISA.RV64.ScriptHashHashed
import BtcLean.Impl.ISA.RV64.ScriptHashRestoreRun

/-!
  # OP_HASH160 in the locking script of a P2SH output on RV64

  The handler pops one item, allocates a 20-byte array, calls Hash160 and
  pushes the array. The allocation and Hash160 are contracts of the library.

  Checked claims:
  * Every run returns nil to the dispatcher.
  * The top item is then the HASH160 of the popped bytes, in a new array.
  * Everything else that the callers use is unchanged.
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
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {vm main value cap g : Word}
  {d depth fee : Nat} {bytes : List UInt8}

private theorem bytes_of_reads {m heap : Memory} {x : Word}
    (h : readLE heap x 1 = readLE m x 1) : heap x = m x := by
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at h
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) h

private theorem at_byte {b x : Word} {size : Nat} (h : size ≤ (x - b).toNat) :
    DisjointRead b size x 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  simpa using h

/-- Every run of the handler returns nil with the digest on the stack. -/
theorem hash160Run (make : CreatesHash p lib H) (hash : Hashes160 p lib H depth fee)
    (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 136 ≤ a.depth ∧ depth ≤ a.depth) (slots : 160 ≤ a.top)
    (code : Linked p I m (btcdRV64OpcodeHash160Base, btcdRV64OpcodeHash160))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (jump : Linked p I m (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline))
    (body : Linked p I m (btcdRV64NewObjectBase, btcdRV64NewObject))
    (callee : Linked p I m (btcdRV64Hash160Base, btcdRV64Hash160))
    (desc : Span p.readable btcdRV64DigestTypeBase btcdRV64DigestType.size ∧
      Span I btcdRV64DigestTypeBase btcdRV64DigestType.size ∧
      Mapped btcdRV64DigestTypeBase btcdRV64DigestType m)
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (start : HashCall (a.sp + 112) vm g ⟨btcdRV64OpcodeHash160Base, r, m⟩)
    (bound : d + 1 ≤ 1000)
    (header : SliceAt m (vm + 288) main (word (d + 1)) 1003)
    (elem : SliceAt m (StackPush.slot main d) value (word bytes.length) cap)
    (input : Span I value bytes.length ∧ Span p.readable value bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (value + word i) = bytes[i].toBitVec)
    (fits : bytes.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (room : H.charge 20 + fee ≤ H.room m)
    (next : ∀ t ptr, t.pc = btcdRV64DispatchOpcodeBase + 2710 → t.regs 2 = a.sp + 112 →
      t.regs 27 = g → t.regs 10 = 0 ∧ t.regs 11 = 0 →
      Hashed p H a g I vm main ptr bytes d (H.charge 20 + fee) m t.mem → Served p lib post t) :
    Served p lib post ⟨btcdRV64OpcodeHash160Base, r, m⟩ := by
  obtain ⟨w, hw⟩ : ∃ w, w = a.sp - word 136 := ⟨_, rfl⟩
  have down : w + 136 = a.sp := hw ▸ BitVec.sub_add_cancel _ _
  have shift (k : Nat) : w + BitVec.ofNat 64 (136 + k) = a.sp + word k := by
    rw [← down, BitVec.add_assoc, word, BitVec.ofNat_add]
    rfl
  have low := f.held.deep
  have base : w.toNat = a.sp.toNat - 136 := hw ▸ StackArea.below_nat (by omega)
  have write : Span p.writable w 296 :=
    hw ▸ f.held.low (k := 136) (n := 296) f.held.write deep.1 (by omega)
  have reads : Span p.readable w 296 :=
    hw ▸ f.held.low (k := 136) (n := 296) f.held.read deep.1 (by omega)
  have aligned : w.toNat % 8 = 0 := by have := f.aligned; omega
  have below {b : Word} {k : Nat} (span : Span a.Off b k) : DisjointRead w 296 b k :=
    hw ▸ belowFrame f.held span deep.1 (by omega)
  have off {b : Word} {k : Nat} (span : Span I b k) : Span a.Off b k := span.mono f.off
  have inner : 24 * d + 24 ≤ 24 * 1003 := by omega
  have slotAligned : (StackPush.slot main d).toNat % 8 = 0 := by
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have engineOff := below own.off
  have slotOff := below (items.off.field (24 * d) 24 inner)
  have even : (vm + 288).toNat % 8 = 0 := by
    have := own.read.1
    rw [BitVec.toNat_add]
    change (vm.toNat + 288) % 2 ^ 64 % 8 = 0
    omega
  have start' : HashCall (w + 248) vm g ⟨btcdRV64OpcodeHash160Base, r, m⟩ := by
    rw [show w + 248 = a.sp + 112 from shift 112]
    exact start
  obtain ⟨w1, req⟩ := hashRequest (g := g) code.2.2 code.1 (below (off code.2.1)) jump.2.2 jump.1
    (below (off jump.2.1)) write aligned
    (hashPop bound start' code.2.2 code.1 (below (off code.2.1)) nip.2.2 nip.1
      (by simpa using (below (off nip.2.1)).storeField 0 136 (by decide)) write aligned
      ⟨aligned, by simpa using reads.field 0 8 (by decide)⟩ ⟨f.guard.1, f.guard.2.1⟩
      (below (off f.guard.2.2))
      (by
        have := f.bound
        have := a.sp.isLt
        rw [BitVec.toNat_add, base]
        change (readLE m (g + 16) 8).toNat < (a.sp.toNat - 136 + 128) % 2 ^ 64
        omega)
      ⟨Nat.mod_one _, by simpa using own.read.field 0 1 (by decide)⟩
      (own.read.field 288 24 (by decide)) even
      (Spend.rvSlot (off := 8) (own.write.field 288 24 (by decide)) even (by decide) (by decide)
        (by decide))
      (items.read.field (24 * d) 24 inner) slotAligned (engineOff.field 288 24 (by decide)) slotOff
      header elem)
  refine .code req.trace ?_
  have byte1 (x : Word) (far : 296 ≤ (x - w).toNat) (miss : 8 ≤ (x - (vm + 296)).toNat) :
      w1.mem x = m x := bytes_of_reads (req.keep (at_byte far) (at_byte miss))
  obtain ⟨saved0, saved1, saved2, saved3, saved4, saved5⟩ := req.saved engineOff
  have head1 := req.head engineOff header
  have countOff {b : Word} {k : Nat} (h : DisjointRead vm 440 b k) :
      DisjointRead (vm + 296) 8 b k := h.storeField 296 8 (by decide)
  have byteOff {x : Word} (away : a.Off x) : 296 ≤ (x - w).toNat :=
    hw ▸ f.held.off_low away deep.1 (by omega)
  have countByte {x : Word} (h : 440 ≤ (x - vm).toNat) : 8 ≤ (x - (vm + 296)).toNat := by
    have := countOff (at_byte h) 0 Nat.one_pos
    simpa using this
  have slotByte {x : Word} (h : 24 * 1003 ≤ (x - main).toNat) :
      24 ≤ (x - StackPush.slot main d).toNat := by
    have := (at_byte h).storeField (24 * d) 24 inner 0 Nat.one_pos
    simpa [StackPush.slot, word] using this
  obtain ⟨f1, grown1⟩ := f.quiet
    (fun x mine => byte1 x (byteOff (f.held.records x mine)) (countByte (own.records mine)))
    fun x mem => byte1 x (byteOff (f.off x mem)) (countByte (own.apart x mem))
  have now1 {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Mapped t.1 t.2 w1.mem := l.now f1
  obtain ⟨pc, r1, m1⟩ := w1
  have at1 := req.pc
  have link1 := req.link
  have sp1 := req.stack
  have g1 := req.thread
  have a10 := req.descriptor
  dsimp only at at1 link1 sp1 g1 a10 byte1 saved0 saved1 saved2 saved3 saved4 saved5 head1 f1 now1
  rw [down] at sp1
  subst pc
  refine make.enter ⟨rfl, now1 body, by dsimp only; rw [link1]; decide,
    ⟨a10, f1.mapped desc.2.1 desc.2.2⟩, desc.1⟩
    (by have := grown1.room; dsimp only at this ⊢; omega)
    ?_
  rintro ⟨pc, r2, m2⟩ made
  have at2 := made.pc.trans link1
  have sp2 := made.stack.trans sp1
  have g2 := made.thread.trans g1
  have kept2 := made.kept
  have grown2 := made.grown
  dsimp only at at2 sp2 g2 kept2 grown2
  rw [sp1] at kept2
  subst pc
  have object2 := GoOwned.fresh f1 made.read made.write made.fresh made.live
  have fresh1 := made.fresh
  dsimp only at object2 fresh1
  generalize ptrIs : r2 10 = ptr at object2 fresh1
  have f2 : GoFrame p H a g I m m2 := GoFrame.stepped f1
    ⟨grown2, fun x safe away => kept2 x safe (f.held.off_high away (by omega))⟩
  have own2 := (own.after grown1).after grown2
  have items2 := (items.after grown1).after grown2
  have slot2 (k : Nat) (low : k = 0 ∨ 16 ≤ k) (hk : k + 8 ≤ 160) :
      readLE m2 (a.sp + word k) 8 = readLE m1 (a.sp + word k) 8 := by
    refine Taproot.read_kept (P := fun x => H.Safe a.sp m1 x ∧ 8 ≤ (x - (a.sp + 8)).toNat)
      (fun x h => kept2 x h.1 h.2) ⟨(f1.slot (by omega)).1, fun i hi =>
        ⟨(f1.slot (off := k) (k := 8) (by omega)).2 i hi, ?_⟩⟩
    have := f1.clear (l := 8) (n := 8) (off := k) (k := 8) (by omega) (by omega) (by omega)
    exact this i hi
  have at_ (k : Nat) (v : Word) (h : readLE m1 (w + BitVec.ofNat 64 (136 + k)) 8 = v) :
      readLE m1 (a.sp + word k) 8 = v := shift k ▸ h
  refine Served.block (hashInvoke (sp := w) (value := value) (len := word bytes.length) (cap := cap)
    (f2.mapped code.2.1 code.2.2) code.1 (below (off code.2.1)) reads write aligned
    (sp2.trans down.symm) ?_ ?_ ?_) ?_
  · rw [show w + 232 = a.sp + word 96 from shift 96, slot2 96 (by decide) (by decide)]
    exact at_ 96 _ saved3
  · rw [show w + 216 = a.sp + word 80 from shift 80, slot2 80 (by decide) (by decide)]
    exact at_ 80 _ saved1
  · rw [show w + 224 = a.sp + word 88 from shift 88, slot2 88 (by decide) (by decide)]
    exact at_ 88 _ saved2
  rintro ⟨pc, r3, m3⟩ ⟨at3, link3, sp3, g3, a3, b3, c3, mem⟩
  dsimp only at at3 link3 sp3 g3 a3 b3 c3 mem
  rw [ptrIs, hashBuffer, show w + 240 = a.sp + word 104 from shift 104] at mem
  rw [down] at sp3
  subst pc
  have writes3 : Changes [(a.sp + word 104, 8)] m2 m3 := by
    rw [mem]
    exact .store (List.mem_singleton_self _) (off := 0) (by decide) (BitVec.add_zero _).symm _ _
  have byte3 (x : Word) (far : 8 ≤ (x - (a.sp + word 104)).toNat) : m3 x = m2 x :=
    writes3 x fun q one => by obtain rfl := List.mem_singleton.mp one; exact far
  have high {x : Word} (away : a.Off x) {k size : Nat} (hk : k + size ≤ 160) :
      size ≤ (x - (a.sp + word k)).toNat := f.held.off_high away (by omega)
  obtain ⟨f3, grown3⟩ := f2.quiet
    (fun x mine => byte3 x (high (f.held.records x mine) (by decide)))
    fun x mem => byte3 x (high (f.off x mem) (by decide))
  have object3 := object2.after grown3
  have area (k size : Nat) (hk : k + size ≤ 160) :
      Span p.writable (a.sp + word k) size ∧ Span p.readable (a.sp + word k) size :=
    ⟨f.held.high f.held.write (by omega), f.held.high f.held.read (by omega)⟩
  refine hash.enter (bytes := bytes) ⟨rfl, f3.mapped callee.2.1 callee.2.2,
    by dsimp only; rw [link3]; decide, ⟨b3, by dsimp only; rw [c3]; exact fits⟩, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ (by
      have one := grown1.room
      have two := grown2.room
      have three := grown3.room
      dsimp only at one two ⊢
      omega) ?_
  · dsimp only
    rw [sp3, a3]
    exact ⟨input.1.mono f3.safe, input.2⟩
  · intro i hi
    dsimp only
    rw [a3, f3.same _ (input.1.2 i hi)]
    exact contents i hi
  · dsimp only
    rw [sp3]
    exact area 8 48 (by decide)
  · dsimp only
    rw [sp3, a3]
    exact f.apart input.1 (by omega)
  · dsimp only
    rw [sp3]
    exact f.aligned
  · dsimp only
    rw [sp3, g3, g2, f3.read f.guard.2.2]
    have := f.bound
    exact ⟨by omega, f.guard.2.1, by omega⟩
  rintro ⟨pc, r4, m4⟩ done
  have at4 := done.pc.trans link3
  have sp4 := done.stack.trans sp3
  have g4 := done.thread.trans (g3.trans g2)
  have kept4 := done.kept
  have grown4 := done.grown
  have digest := done.digest
  dsimp only at at4 sp4 g4 kept4 grown4 digest
  rw [sp3] at kept4 digest
  subst pc
  have f4 : GoFrame p H a g I m m4 := GoFrame.stepped f3
    ⟨grown4, fun x safe away => kept4 x safe (high away (by decide))⟩
  have object4 := object3.after grown4
  have slot4 (k : Nat) (low : k = 0 ∨ 56 ≤ k) (hk : k + 8 ≤ 160) :
      readLE m4 (a.sp + word k) 8 = readLE m3 (a.sp + word k) 8 := by
    refine Taproot.read_kept (P := fun x => H.Safe a.sp m3 x ∧ 48 ≤ (x - (a.sp + 8)).toNat)
      (fun x h => kept4 x h.1 h.2) ⟨(f3.slot (by omega)).1, fun i hi =>
        ⟨(f3.slot (off := k) (k := 8) (by omega)).2 i hi, ?_⟩⟩
    have := f3.clear (l := 8) (n := 48) (off := k) (k := 8) (by omega) (by omega) (by omega)
    exact this i hi
  have word3 (k : Nat) (low : k = 0 ∨ 56 ≤ k) (hk : k + 8 ≤ 104 ∨ 112 ≤ k) (top : k + 8 ≤ 160) :
      readLE m3 (a.sp + word k) 8 = readLE m1 (a.sp + word k) 8 := by
    refine Eq.trans ?_ (slot2 k (by omega) top)
    rw [mem]
    exact (f.clear (l := 104) (n := 8) (off := k) (k := 8) (by omega) (by omega)
      (by omega)).read_store _ _
  have saved : readLE m4 (a.sp + word 104) 8 = ptr := by
    rw [slot4 104 (by decide) (by decide), mem]
    exact Scan.read_eight _ _ _
  have objectText : DisjointRead ptr 20 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size :=
    fun i hi => object4.apart _ (code.2.1.2 i hi)
  refine Served.block (fillHashObject (sp := a.sp) (f4.mapped code.2.1 code.2.2) code.1 objectText
    (area 8 20 (by decide)).2 object4.write (object4.frame f4 (off := 8) (l := 20) (by omega)).flip
    sp4 ⟨by
      have := f.aligned
      rw [BitVec.toNat_add]
      change (a.sp.toNat + 104) % 2 ^ 64 % 8 = 0
      omega, (area 104 8 (by decide)).2⟩ saved) ?_
  rintro ⟨pc, r5, m5⟩ ⟨at5, sp5, g5, a5, -, copied⟩
  dsimp only at at5 sp5 g5 a5 copied
  subst pc
  obtain ⟨f5, object5⟩ := f4.wrote object4 copied.1
  have objectEngine : DisjointRead ptr 20 vm 440 := own.miss fun i hi l =>
    fresh1 i hi (grown1.live _ l)
  have objectItems : DisjointRead ptr 20 main (24 * 1003) := items.miss fun i hi l =>
    fresh1 i hi (grown1.live _ l)
  have byte5 (x : Word) (safe : H.Safe a.sp m x) (far : 296 ≤ (x - w).toNat) : m5 x = m1 x := by
    have safe1 := safe.grown grown1
    have away (k size : Nat) (hk : k + size ≤ 160) : size ≤ (x - (a.sp + word k)).toNat := by
      have := (at_byte far).storeField (136 + k) size (by omega) 0 Nat.one_pos
      rw [shift k] at this
      simpa using this
    have object : 20 ≤ (x - ptr).toNat := by
      by_contra! inside
      have bad := fresh1 _ inside
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        at bad
      exact bad safe1.live
    refine (bytes_of_reads (copied.1 x 1 (at_byte object))).trans ?_
    refine (kept4 x ((safe1.grown grown2).grown grown3) (away 8 48 (by decide))).trans ?_
    exact (byte3 x (away 104 8 (by decide))).trans
      (kept2 x safe1 (away 8 8 (by decide)))
  have field5 (o k : Nat) (hk : o + k ≤ 440) :
      readLE m5 (vm + word o) k = readLE m1 (vm + word o) k :=
    Taproot.read_kept (P := fun x => H.Safe a.sp m x ∧ 296 ≤ (x - w).toNat)
      (fun x h => byte5 x h.1 h.2) ⟨(own.read.field o k hk).1, fun i hi =>
        ⟨(own.safe.field o k hk).2 i hi, engineOff.field o k hk i hi⟩⟩
  have word5 (k : Nat) (low : k = 0 ∨ 56 ≤ k) (hk : k + 8 ≤ 104 ∨ 112 ≤ k) (top : k + 8 ≤ 160) :
      readLE m5 (a.sp + word k) 8 = readLE m1 (a.sp + word k) 8 :=
    (copied.1 _ _ (object4.frame f4 (off := k) (l := 8) (by omega)).flip).trans
      ((slot4 k low top).trans (word3 k low hk top))
  have header5 : SliceAt m5 (vm + 288) main (word d) (word 1003) := by
    obtain ⟨h0, h1, h2⟩ := head1
    simp only [BitVec.add_assoc] at h0 h1 h2
    simp only [SliceAt, BitVec.add_assoc]
    exact ⟨(field5 288 8 (by decide)).trans h0, (field5 296 8 (by decide)).trans h1,
      (field5 304 8 (by decide)).trans h2⟩
  have even5 (k : Nat) (hk : k + 8 ≤ 160) (e : k % 8 = 0) :
      DataAccess p.readable (a.sp + word k) 8 := f.load (by omega) e
  have codeEngine : DisjointRead vm 440 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size :=
    fun i hi => own.apart _ (code.2.1.2 i hi)
  have itemsOff {b : Word} {k : Nat} (span : Span I b k) :
      DisjointRead (StackPush.slot main d) 24 b k :=
    DisjointRead.storeField (fun i hi => items.apart _ (span.2 i hi)) (24 * d) 24 inner
  refine Served.block (hashRoom (slots := 1003) (f5.mapped code.2.1 code.2.2) code.1 (sp5.trans sp4)
    (even5 152 (by decide) (by decide))
    ((word5 152 (by decide) (by decide) (by decide)).trans (at_ 152 _ saved5)) own.read align
    header5 (by omega) (by decide)) ?_
  rintro ⟨pc, r6, m6⟩ ⟨at6, sp6, g6, a6, b6, c6, d6, mem⟩
  dsimp only at at6 sp6 g6 a6 b6 c6 d6 mem
  subst pc m6
  refine Served.block (storeHash (f5.mapped code.2.1 code.2.2) code.1 codeEngine
    (itemsOff code.2.1) own.write align (items.write.field (24 * d) 24 inner) slotAligned
    (fun i hi => own.apart _ (barrier.1.2 i hi)) (itemsOff barrier.1) barrier.2.1
    ((f5.read barrier.1).trans barrier.2.2) a6 c6 d6) ?_
  rintro ⟨pc, r7, m7⟩ ⟨at7, sp7, g7, mem⟩
  dsimp only at at7 sp7 g7 mem
  rw [b6, a5] at mem
  subst pc
  have slotEngine : DisjointRead (StackPush.slot main d) 24 vm 440 :=
    apart.storeField (24 * d) 24 inner
  have byte7 (x : Word) (count : 8 ≤ (x - (vm + 296)).toNat)
      (slot : 24 ≤ (x - StackPush.slot main d).toNat) : m7 x = m5 x := by
    rw [mem]
    exact bytes_of_reads (StackPush.read (at_byte count) (at_byte slot) _ _ _ _)
  have word7 (k : Nat) (low : k = 0 ∨ 56 ≤ k) (hk : k + 8 ≤ 104 ∨ 112 ≤ k) (top : k + 8 ≤ 160) :
      readLE m7 (a.sp + word k) 8 = readLE m1 (a.sp + word k) 8 := by
    rw [mem]
    exact (StackPush.read (countOff (own.frame f (off := k) (l := 8) (by omega)).flip)
      ((items.frame f (off := k) (l := 8) (by omega)).flip.storeField (24 * d) 24 inner)
      _ _ _ _).trans (word5 k low hk top)
  have zero : a.sp + word 0 = a.sp := BitVec.add_zero _
  have linked : readLE m7 a.sp 8 = btcdRV64DispatchOpcodeBase + 2710 := by
    have h := (word7 0 (by decide) (by decide) (by decide)).trans (at_ 0 _ saved0)
    rw [zero] at h
    exact h.trans start.2.1
  obtain ⟨f7, grown7⟩ := f5.quiet
    (fun x mine => byte7 x (countByte (own.records mine)) (slotByte (items.records mine)))
    fun x mem => byte7 x (countByte (own.apart x mem)) (slotByte (items.apart x mem))
  obtain ⟨before, ⟨_, r8, m8⟩, path, -, last, at8, sp8, g8, mem8, nil8⟩ :=
    leaveHashHandler (r := r7) (f7.mapped code.2.1 code.2.2) code.1 (sp7.trans sp6) linked
      (by decide) (by simpa [zero] using even5 0 (by decide) (by decide))
  dsimp only at at8 sp8 g8 mem8 nil8
  subst m8
  have objectSlot : DisjointRead (StackPush.slot main d) 24 ptr 20 :=
    (objectItems.field (24 * d) 24 inner).flip
  have pushed := StackPush.fields (d := d) (slots := 1003) header5 slotEngine ptr 20 20
  rw [← mem] at pushed
  have total : H.Grown (H.charge 20 + fee) m m7 := by
    have copyGrown : H.Grown 0 m4 m5 := .plain fun x mine =>
      bytes_of_reads (copied.1 x 1 (at_byte (object4.records mine)))
    simpa using (((((grown1.trans grown2).trans grown3).trans grown4).trans copyGrown).trans grown7)
  refine .code (path.tail last) (next _ ptr at8 sp8 (g8.trans (g7.trans (g6.trans (g5.trans g4))))
    nil8 {
      frame := f7
      grown := total
      object := object5.after grown7
      fresh := fun i hi l => fresh1 i hi (grown1.live _ l)
      digest := fun i hi => ?_
      header := pushed.1
      item := pushed.2
      link := ?_
      rest := fun x safe far count slot => ?_ })
  · have one : 8 ≤ (ptr + word i - (vm + 296)).toNat := (countOff objectEngine.flip) i hi
    refine (byte7 _ one (objectSlot i hi)).trans ((copied.2 i hi).trans ?_)
    exact digest i hi
  · refine (word7 112 (by decide) (by decide) (by decide)).trans ?_
    have h := saved4
    rw [show w + 248 = a.sp + word 112 from shift 112] at h
    exact h
  · exact (byte7 x count slot).trans ((byte5 x safe (hw ▸ far)).trans (byte1 x (hw ▸ far) count))

end BtcLean.Impl.ISA.RV64.ScriptHash
