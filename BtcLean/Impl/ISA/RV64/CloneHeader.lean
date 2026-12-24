import BtcLean.Impl.ISA.RV64.CloneSaved

/-!
  # The local header of RV64 shallowCopyTx

  The routine builds the header of the copy in its frame while it allocates
  the tables and the records.

  Checked claims:
  * The saved words and the header survive every store outside them.
  * Each allocation of the routine meets its entry condition.
-/

namespace BtcLean.Impl.ISA.RV64.Clone

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend.TxRead (count entry)

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call} {m heap out : Memory}
  {spent n k : Nat} {a b x : Word} {s t : State} {ins outs : Word}

/-- The local header of the copy. -/
structure Header (c : Call) (ins outs : Word) (m heap : Memory) : Prop where
  /-- The version. -/
  version : (readLE heap (c.sp + 136) 4).truncate 32 = (readLE m c.tx 8).truncate 32
  /-- The input table. -/
  ins : readLE heap (c.sp + 144) 8 = ins
  /-- The number of inputs. -/
  numIn : readLE heap (c.sp + 152) 8 = word (count m (c.tx + 8))
  /-- The capacity of the input table. -/
  capIn : readLE heap (c.sp + 160) 8 = word (count m (c.tx + 8))
  /-- The output table. -/
  outs : readLE heap (c.sp + 168) 8 = outs
  /-- The number of outputs. -/
  numOut : readLE heap (c.sp + 176) 8 = word (count m (c.tx + 32))
  /-- The capacity of the output table. -/
  capOut : readLE heap (c.sp + 184) 8 = word (count m (c.tx + 32))
  /-- The lock time. -/
  lockTime : (readLE heap (c.sp + 192) 4).truncate 32 = (readLE m (c.tx + 56) 8).truncate 32

/-- A length word is the encoding of the length. -/
theorem count_word : word (count m a) = readLE m (a + 8) 8 := by
  rw [count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- One store in the frame. -/
theorem frame_store {off n : Nat} (fits : off + n ≤ 232) (m : Memory) (v : Word) :
    Changes c.frame m (storeLE n m (c.sp + BitVec.ofNat 64 off) v) :=
  .store (off := off) (List.mem_cons_self) fits rfl _ _

/-- One store of the argument slot. -/
theorem slot_store (m : Memory) (v : Word) :
    Changes c.frame m (storeLE 8 m (c.sp + 240) v) :=
  .store (off := 0) (.tail _ (.head _)) (by decide : 0 + 8 ≤ 8) (BitVec.add_zero _).symm _ _

/-- A store to another slot of the frame keeps a read. -/
theorem slot_apart {off n k w : Nat} (gap : off + n ≤ k ∨ k + w ≤ off) (low : off + n ≤ 248)
    (high : k + w ≤ 248) (m : Memory) (v : Word) :
    readLE (storeLE n m (c.sp + BitVec.ofNat 64 off) v) (c.sp + BitVec.ofNat 64 k) w =
      readLE m (c.sp + BitVec.ofNat 64 k) w := by
  refine (DisjointRead.atOffsets _ fun i => ?_).read_store _ _
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The saved words survive a store between them. -/
theorem Saved.store (saved : Saved c heap) {off n : Nat} (low : 8 ≤ off) (fits : off + n ≤ 240)
    (v : Word) : Saved c (storeLE n heap (c.sp + BitVec.ofNat 64 off) v) := by
  have first := slot_apart (c := c) (off := off) (n := n) (k := 0) (w := 8) (.inr (by omega))
    (by omega) (by decide) heap v
  rw [BitVec.add_zero] at first
  exact ⟨first.trans saved.link,
    (slot_apart (k := 240) (.inl fits) (by omega) (by decide) heap v).trans saved.tx⟩

/-- A read of the frame keeps its value when the frame does. -/
theorem Call.Same.keep (same : c.Same heap out) {off n : Nat} (fits : off + n ≤ 248) :
    readLE out (c.sp + BitVec.ofNat 64 off) n = readLE heap (c.sp + BitVec.ofNat 64 off) n := by
  have eq := Spend.read_same (a := c.sp + BitVec.ofNat 64 off) (heap := out) (m := heap)
    (size := n) (off := 0) (count := n) (fun b hb => by
      rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
      exact same (off + b) (by omega)) (by omega)
  simpa [word] using eq

/-- The saved words survive when the frame does. -/
theorem Saved.after (saved : Saved c heap) (same : c.Same heap out) : Saved c out := by
  have first := same.keep (off := 0) (n := 8) (by decide)
  rw [BitVec.add_zero] at first
  exact ⟨first.trans saved.link, (same.keep (by decide)).trans saved.tx⟩

/-- The local header survives when the frame does. -/
theorem Header.after (head : Header c a b m heap) (same : c.Same heap out) :
    Header c a b m out :=
  ⟨(congrArg _ (same.keep (off := 136) (n := 4) (by decide))).trans head.version,
    (same.keep (off := 144) (by decide)).trans head.ins,
    (same.keep (off := 152) (by decide)).trans head.numIn,
    (same.keep (off := 160) (by decide)).trans head.capIn,
    (same.keep (off := 168) (by decide)).trans head.outs,
    (same.keep (off := 176) (by decide)).trans head.numOut,
    (same.keep (off := 184) (by decide)).trans head.capOut,
    (congrArg _ (same.keep (off := 192) (n := 4) (by decide))).trans head.lockTime⟩

/-- The local header survives a store outside it. -/
theorem Header.store (head : Header c a b m heap) {off n : Nat}
    (gap : off + n ≤ 136 ∨ 200 ≤ off) (fits : off + n ≤ 248) (v : Word) :
    Header c a b m (storeLE n heap (c.sp + BitVec.ofNat 64 off) v) := by
  have keep (k w : Nat) (low : 136 ≤ k) (high : k + w ≤ 200) :=
    slot_apart (c := c) (off := off) (n := n) (k := k) (w := w) (by omega) fits (by omega) heap v
  exact ⟨(congrArg _ (keep 136 4 (by decide) (by decide))).trans head.version,
    (keep 144 8 (by decide) (by decide)).trans head.ins,
    (keep 152 8 (by decide) (by decide)).trans head.numIn,
    (keep 160 8 (by decide) (by decide)).trans head.capIn,
    (keep 168 8 (by decide) (by decide)).trans head.outs,
    (keep 176 8 (by decide) (by decide)).trans head.numOut,
    (keep 184 8 (by decide) (by decide)).trans head.capOut,
    (congrArg _ (keep 192 4 (by decide) (by decide))).trans head.lockTime⟩

/-- An allocation of the copy. -/
theorem Entry.table (entry : Entry p H c s) (make : MakesTables p lib H)
    (still : Still H c spent s.mem t.mem) {e : Element} (known : e ∈ elements)
    (desc : (e.base, e.image) ∈ Clone.types) {link : Word}
    (pc : t.pc = btcdRV64MakeSliceTrampolineBase) (back : t.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : t.regs 2 = c.sp) (type : t.regs 10 = e.base)
    (size : t.regs 11 = word n ∧ t.regs 12 = word n) (small : n < 2 ^ 63)
    (room : spent + H.charge (e.width * n) ≤ H.room s.mem)
    {post : State → Prop}
    (next : ∀ u, u.pc = link → u.regs 2 = c.sp → u.regs 27 = t.regs 27 →
      SliceReply p H (e.width * n) t u → (u.regs 10).toNat % 8 = 0 →
      Still H c (spent + H.charge (e.width * n)) s.mem u.mem → c.Same t.mem u.mem →
      Served p lib post u) : Served p lib post t := by
  have site := entry.site still
  have jump : (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline) ∈ texts :=
    .tail _ (.head _)
  have body : (btcdRV64MakeSliceBase, btcdRV64MakeSlice) ∈ texts := .tail _ (.tail _ (.head _))
  have used := still.grown.room
  exact make.enter (site.code _ jump) (entry.code _ jump).1 (site.code _ body) known
    (site.types _ desc) ((entry.types _ desc).1.mono fun _ h => h.read) pc back even type size
    small (by omega) fun u reply lined => next u (reply.pc.trans back) (reply.stack.trans stack)
      reply.thread reply lined (still.alloc stack reply) fun i hi =>
        reply.kept _ (by rw [stack]; exact entry.held hi still)

end BtcLean.Impl.ISA.RV64.Clone
