import BtcLean.Impl.ISA.HashSlice
import BtcLean.Impl.ISA.RV64.ExecuteEqualEnter
import BtcLean.Impl.ISA.RV64.ExecuteEqualInvoke
import BtcLean.Impl.ISA.RV64.ExecuteEqualObject
import BtcLean.Impl.ISA.RV64.ExecuteEqualStore
import BtcLean.Impl.ISA.RV64.ExecuteMemEqual
import BtcLean.Impl.ISA.RV64.ExecutePopTop
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.ScriptHashPopped
import BtcLean.Impl.ISA.RV64.ScriptHashRestoreRun

/-!
  # One pop of OP_EQUAL in the locking script of a P2SH output on RV64

  Checked claims:
  * The internal pop returns the top item and leaves one item less.
  * Other bytes in use and the frame of the handler are unchanged.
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
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {vm main left right lcap rcap g ret : Word}
  {value len cap : Word} {d : Nat}

/-- Equal reads of one byte. -/
theorem byte_of_read {m heap : Memory} {x : Word}
    (h : readLE heap x 1 = readLE m x 1) : heap x = m x := by
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at h
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) h

/-- One byte outside a range. -/
theorem at_byte {b x : Word} {size : Nat} (h : size ≤ (x - b).toNat) :
    DisjointRead b size x 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  simpa using h

private theorem nip_read {x : Memory} {w v l b : Word} {n k : Nat} (one : DisjointRead w 8 b k)
    (two : DisjointRead (v + 8) 8 b k) : readLE (nippedAt x w v l n) b k = readLE x b k :=
  (two.read_store _ _).trans (DisjointRead.read_store (by simpa using one) _ _)

/-- The count field of the data stack misses other fields of the engine. -/
private theorem count_gap {v : Word} {o : Nat} (_ : v.toNat + 440 ≤ 2 ^ 64) (ho : o + 8 ≤ 440)
    (miss : o + 8 ≤ 296 ∨ 304 ≤ o) : DisjointRead (v + 288 + 8) 8 (v + word o) 8 := by
  intro i hi
  rw [show v + 288 + 8 = v + BitVec.ofNat 64 296 from BitVec.add_assoc _ _ _]
  simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A memory that differs only in the area and in the count of the stack. -/
theorem Popped.of {heap : Memory} (f : GoFrame p H a g I m m) (own : GoOwned p H a I vm 440 m)
    (deep : 136 ≤ a.depth) (slots : 168 ≤ a.top)
    (rest : ∀ x, 304 ≤ (x - (a.sp - word 136)).toNat → 8 ≤ (x - (vm + 296)).toNat → heap x = m x)
    (header : SliceAt heap (vm + 288) main (word d) 1003)
    (back : readLE heap a.sp 8 = ret)
    (engine : readLE heap (a.sp + 160) 8 = vm)
    (link : readLE heap (a.sp + word 120) 8 = readLE m (a.sp + word 120) 8) :
    Popped p H a g ret I vm main d 0 m heap := by
  have farOff {x : Word} (away : a.Off x) : 304 ≤ (x - (a.sp - word 136)).toNat :=
    f.held.off_low away deep (by omega)
  have count {x : Word} (h : 440 ≤ (x - vm).toNat) : 8 ≤ (x - (vm + 296)).toNat := by
    have := (at_byte h).storeField 296 8 (by decide) 0 Nat.one_pos
    simpa using this
  obtain ⟨frame, grown⟩ := f.quiet
    (fun x mine => rest x (farOff (f.held.records x mine)) (count (own.records mine)))
    fun x mem => rest x (farOff (f.off x mem)) (count (own.apart x mem))
  exact ⟨frame, grown, header, back, engine, link, fun x _ far miss => rest x far miss⟩

/-- A read outside the area and the count of the stack. -/
theorem Popped.read {cost k : Nat} {heap : Memory} {b : Word}
    (h : Popped p H a g ret I vm main d cost m heap) (safe : Span (H.Safe a.sp m) b k)
    (gap : DisjointRead (a.sp - word 136) 304 b k) (far : DisjointRead (vm + 296) 8 b k) :
    readLE heap b k = readLE m b k :=
  Taproot.read_kept (P := fun x => H.Safe a.sp m x ∧ 304 ≤ (x - (a.sp - word 136)).toNat ∧
      8 ≤ (x - (vm + 296)).toNat) (fun x s => h.rest x s.1 s.2.1 s.2.2)
    ⟨safe.1, fun i hi => ⟨safe.2 i hi, gap i hi, far i hi⟩⟩

/-- The writes of the internal pop. -/
private theorem Popped.nip {heap : Memory} {l : Word} (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (deep : 136 ≤ a.depth) (slots : 168 ≤ a.top)
    (h : Popped p H a g ret I vm main (d + 1) 0 m heap) :
    Popped p H a g ret I vm main d 0 m (nippedAt heap (a.sp - word 136) (vm + 288) l d) ∧
      ∀ k, k + 8 ≤ 168 → readLE (nippedAt heap (a.sp - word 136) (vm + 288) l d)
        (a.sp + word k) 8 = readLE heap (a.sp + word k) 8 := by
  have low := f.held.deep
  have base : (a.sp - word 136).toNat = a.sp.toNat - 136 := StackArea.below_nat (by omega)
  have engineOff : DisjointRead (a.sp - word 136) 304 vm 440 :=
    belowFrame f.held own.off deep (by omega)
  have vmFit : vm.toNat + 440 ≤ 2 ^ 64 := own.read.1
  generalize hw : a.sp - word 136 = w at base engineOff ⊢
  generalize mem : nippedAt heap w (vm + 288) l d = out
  have frameW (k : Nat) (hk : k + 8 ≤ 168) : DisjointRead w 8 (a.sp + word k) 8 := by
    intro i hi
    have := (f.held.base f.held.write).1
    rw [word, BitVec.toNat_sub, base, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  have count (k : Nat) (hk : k + 8 ≤ 168) :
      DisjointRead (vm + 288 + 8) 8 (a.sp + word k) 8 := by
    rw [BitVec.add_assoc]
    exact (own.frame f (off := k) (l := 8) (by omega)).flip.storeField 296 8 (by decide)
  have words (k : Nat) (hk : k + 8 ≤ 168) :
      readLE out (a.sp + word k) 8 = readLE heap (a.sp + word k) 8 := by
    rw [← mem]
    exact nip_read (frameW k hk) (count k hk)
  have byte (x : Word) (far : 304 ≤ (x - w).toNat) (miss : 8 ≤ (x - (vm + 296)).toNat) :
      out x = heap x := by
    refine byte_of_read ?_
    rw [← mem]
    refine nip_read (by simpa using (at_byte far).storeField 0 8 (by decide)) ?_
    rw [BitVec.add_assoc]
    exact at_byte miss
  have field (o : Nat) (ho : o + 8 ≤ 440) (miss : o + 8 ≤ 296 ∨ 304 ≤ o) :
      readLE out (vm + word o) 8 = readLE heap (vm + word o) 8 := by
    rw [← mem]
    exact nip_read (by simpa using (engineOff.field o 8 ho).storeField 0 8 (by decide))
      (count_gap vmFit ho miss)
  have away {x : Word} (off : a.Off x) (miss : 440 ≤ (x - vm).toNat) : out x = heap x := by
    refine byte x (hw ▸ f.held.off_low off deep (by omega)) ?_
    have := (at_byte miss).storeField 296 8 (by decide) 0 Nat.one_pos
    simpa using this
  obtain ⟨frame, grown⟩ := h.frame.quiet
    (fun x mine => away (f.held.records x mine) (own.records mine))
    fun x mem => away (f.off x mem) (own.apart x mem)
  obtain ⟨h0, -, h2⟩ := h.header
  have at288 : vm + word 288 = vm + 288 := rfl
  have at304 : vm + word 304 = vm + 288 + 16 := (BitVec.add_assoc vm 288 16).symm
  have at0 : a.sp + word 0 = a.sp := BitVec.add_zero _
  have at160 : a.sp + word 160 = a.sp + 160 := rfl
  have header : SliceAt out (vm + 288) main (word d) 1003 := by
    have one := field 288 (by decide) (by decide)
    have two := field 304 (by decide) (by decide)
    rw [at288] at one
    rw [at304] at two
    have h0' : readLE heap (vm + 288) 8 = main := by simpa using h0
    exact ⟨by simpa using one.trans h0', by rw [← mem]; exact Scan.read_eight _ _ _, two.trans h2⟩
  have back := words 0 (by decide)
  have engine := words 160 (by decide)
  rw [at0] at back
  rw [at160] at engine
  exact ⟨⟨frame, h.grown.trans grown, header, back.trans h.back, engine.trans h.engine,
    (words 120 (by decide)).trans h.link,
    fun x safe far miss => (byte x (hw ▸ far) miss).trans (h.rest x safe far miss)⟩, words⟩

/-- Every run of the internal pop returns the top item. -/
theorem popStep {heap : Memory} (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 136 ≤ a.depth) (slots : 168 ≤ a.top)
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN)) (bound : d + 1 ≤ 1000)
    (h : Popped p H a g ret I vm main (d + 1) 0 m heap)
    (item : SliceAt m (StackPush.slot main d) value len cap)
    (even : r 1 &&& ~~~1 = r 1) (top : r 2 = a.sp) (thread : r 27 = g)
    (ptr : r 10 = vm + 288) (zero : r 11 = 0)
    (next : ∀ r' out, r' 2 = a.sp → r' 27 = g → r' 10 = value → r' 11 = len → r' 13 = 0 →
      Popped p H a g ret I vm main d 0 m out →
      (∀ k, k + 8 ≤ 168 → readLE out (a.sp + word k) 8 = readLE heap (a.sp + word k) 8) →
      Served p lib post ⟨r 1, r', out⟩) :
    Served p lib post ⟨btcdRV64NipNBase, r, heap⟩ := by
  obtain ⟨w, hw⟩ : ∃ w, w = a.sp - word 136 := ⟨_, rfl⟩
  have down : w + 136 = a.sp := hw ▸ BitVec.sub_add_cancel _ _
  have low := f.held.deep
  have base : w.toNat = a.sp.toNat - 136 := hw ▸ StackArea.below_nat (by omega)
  have write : Span p.writable w 304 :=
    hw ▸ f.held.low (k := 136) (n := 304) f.held.write deep (by omega)
  have reads : Span p.readable w 304 :=
    hw ▸ f.held.low (k := 136) (n := 304) f.held.read deep (by omega)
  have aligned : w.toNat % 8 = 0 := by have := f.aligned; omega
  have below {b : Word} {k : Nat} (span : Span a.Off b k) : DisjointRead w 304 b k :=
    hw ▸ belowFrame f.held span deep (by omega)
  have below136 {b : Word} {k : Nat} (span : Span a.Off b k) : DisjointRead w 136 b k := by
    simpa using (below span).storeField 0 136 (by decide)
  have inner : 24 * d + 24 ≤ 24 * 1003 := by omega
  have slotAligned : (StackPush.slot main d).toNat % 8 = 0 := by
    rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have slotOff : DisjointRead w 304 (StackPush.slot main d) 24 :=
    below (items.off.field (24 * d) 24 inner)
  have slotEngine : DisjointRead vm 440 (StackPush.slot main d) 24 :=
    (apart.storeField (24 * d) 24 inner).flip
  have slotSafe : Span (H.Safe a.sp m) (StackPush.slot main d) 24 :=
    items.safe.field (24 * d) 24 inner
  have engineOff := below own.off
  have aligned288 : (vm + 288).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (vm.toNat + 288) % 2 ^ 64 % 8 = 0
    have := own.read.1
    omega
  have enough : (readLE m (g + 16) 8).toNat < (w + 128).toNat := by
    have := f.bound
    have := a.sp.isLt
    rw [BitVec.toNat_add, base]
    change _ < (a.sp.toNat - 136 + 128) % 2 ^ 64
    omega
  have item' : SliceAt heap (StackPush.slot main d) value len cap := by
    have far : DisjointRead (vm + 296) 8 (StackPush.slot main d) 24 :=
      slotEngine.storeField 296 8 (by decide)
    have one (o : Nat) (ho : o + 8 ≤ 24) := h.read (slotSafe.field o 8 ho)
      (hw ▸ slotOff.field o 8 ho) (far.field o 8 ho)
    exact ⟨by simpa [word] using (one 0 (by decide)).trans (by simpa [word] using item.1),
      (one 8 (by decide)).trans item.2.1, (one 16 (by decide)).trans item.2.2⟩
  have update : DataAccess p.writable (vm + 288 + 8) 8 :=
    Spend.rvSlot (off := 8) (own.write.field 288 24 (by decide)) aligned288 (by decide)
      (by decide) (by decide)
  refine Served.block (OpCheckSig.returns_arrive (nipTop (sp := w) (vm := vm + 288)
    (main := main) (d := d) (value := value) (len := len) (cap := cap)
    (bound.trans (by decide)) (h.frame.mapped nip.2.1 nip.2.2) nip.1 (below136 (nip.2.1.mono f.off))
    (by simpa using write.field 0 136 (by decide)) aligned
    ⟨aligned, by simpa using reads.field 0 8 (by decide)⟩ (top.trans down.symm)
    (by rw [thread]; exact ⟨f.guard.1, f.guard.2.1⟩)
    (by rw [thread, h.frame.read f.guard.2.2]; exact enough)
    (own.read.field 288 24 (by decide)) aligned288 update
    (items.read.field (24 * d) 24 inner) slotAligned
    (by simpa using (engineOff.field 288 24 (by decide)).storeField 0 136 (by decide))
    (by simpa using slotOff.storeField 0 136 (by decide)) ptr zero even (by simpa using h.header.1)
    h.header.2.1
    item')) ?_
  rintro ⟨pc, r', out⟩ ⟨at', sp', g', mem, value', len', -, zero', -⟩
  dsimp only at at' sp' g' mem value' len' zero'
  subst pc
  obtain ⟨popped, words⟩ := Popped.nip (l := r 1) f own deep slots h
  rw [← hw, ← mem] at popped words
  exact next r' out (sp'.trans top) (g'.trans thread) value' len' zero' popped words

end BtcLean.Impl.ISA.RV64.ScriptHash
