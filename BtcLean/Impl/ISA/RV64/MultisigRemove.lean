import BtcLean.Impl.ISA.RV64.ExecuteParseSlice
import BtcLean.Impl.ISA.RV64.MultisigCode
import BtcLean.Impl.ISA.RV64.MultisigExtra
import BtcLean.Impl.ISA.RV64.MultisigRemoving
import BtcLean.Impl.ISA.RV64.MultisigReturn
import BtcLean.Impl.ISA.RV64.RemovalRun

/-!
  # The signatures leave the script code in btcd's RV64 opcodeCheckMultiSig

  Checked claims:
  * The opcode starts with the script after the last executed
    OP_CODESEPARATOR.
  * One pass of the loop removes the pushes of one signature.
  * After the loop the script code is the one of the Script rule.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src : Word} {depth cap i : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost : Nat} {flags : Script.Flags} {script code : List UInt8} {start m : Memory}
  {s : State} {recs : List Word} {x : Item}

/-- The addresses of the call of removeSignature. -/
def removalCall (sp thread src ptr : Word) (cap : Nat) : Removal.Call :=
  ⟨sp - word 56, thread, btcdRV64OpCheckMultiSigBase + 1454, src, cap, ptr⟩

/-- The code of removeSignature is part of the linked code. -/
theorem removal_text {t : Word × Array (BitVec 8)} (mem : t ∈ Removal.texts) : t ∈ texts :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ mem))

/-- The facts of the opcode give the facts of the call. -/
theorem removal_env (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start m) (at_ : x.At p I start)
    (coded : Scripted p H sp depth recs src cap code m) :
    Removal.Env p H (removalCall sp c.thread src x.ptr cap) code x.bytes m ∧
      Removal.Frame p H (removalCall sp c.thread src x.ptr cap) code.length x.bytes.length := by
  have deep := frame.deep.1
  dsimp only at deep
  have g : GoFrame p H (removalCall sp c.thread src x.ptr cap).area c.thread I start m :=
    f.callee (k := 56) (d := 128) (top := 96) (by dsimp only; omega) (by dsimp only; omega) rfl
  have source := coded.source.callee f.held (k := 56) (d := 128) (top := 96)
    (by dsimp only; omega) (by dsimp only; omega)
  have type := env.data (btcdRV64ByteTypeBase, btcdRV64ByteType) (by simp [datas, Legacy.types])
  have guard : Span (Seen p I) (c.thread + 16) 8 :=
    ⟨f.guard.2.1.1, fun i hi => ⟨f.guard.2.1.2 i hi, f.guard.2.2.2 i hi⟩⟩
  exact ⟨{
    used := g.used
    guard := seen_input g guard
    bound := by rw [show (removalCall sp c.thread src x.ptr cap).thread = c.thread from rfl,
      g.read f.guard.2.2]; exact g.bound
    script := ⟨source.1.1, fun i hi => ⟨source.1.2 i hi, source.2.2.2 i hi, source.2.1.2 i hi⟩⟩
    bytes := coded.bytes
    owned := seen_input g at_.1
    payload := item_now g at_
    flag := ⟨⟨env.scalar.1.1, g.off _ env.scalar.1.2, g.safe _ env.scalar.1.2⟩,
      (g.same _ env.scalar.1.2).trans env.scalar.2⟩
    type := ⟨seen_input g ⟨type.1.1, fun i hi => ⟨type.1.2 i hi, type.2.1.2 i hi⟩⟩, type.now g⟩
    loaded := fun t mem => linked_now g (env.text t (removal_text mem)) }, {
    even := show (btcdRV64OpCheckMultiSigBase + 1454 : Word) &&& ~~~1 =
      btcdRV64OpCheckMultiSigBase + 1454 by decide
    aligned := g.aligned
    held := g.held
    guard := f.guard.1
    room := coded.room
    small := coded.small
    limit := at_.2.2.1
    code := fun t mem => (env.text t (removal_text mem)).1 }⟩

/-- The opcode computes the script code. -/
theorem Popped.load {spent : Nat} (at_ : Popped p H I sp depth c flags start keys sigs spent recs s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) :
    CheckedArrives p s (Removing p H I sp depth c flags start keys sigs recs spent 0
      (script.drop cur.sep)) := by
  obtain ⟨pc, ⟨stack, thread, self⟩, paused, tables⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread self paused tables
  subst pc
  have f := paused.frame
  have ⟨_, fixed2, fixed3⟩ := env.fixed
  have early (off : Nat) (fits : off + 8 ≤ 72) : readLE m (c.vm + 304 + BitVec.ofNat 64 off) 8 =
      readLE start (c.vm + 304 + BitVec.ofNat 64 off) 8 := f.read (fixed2.field off 8 fits)
  have fits := frame.fits
  obtain ⟨span, one, two, three⟩ := env.record
  have own := span.mono fun _ h => h.2
  have row : cur.table + 24 * word cur.index = cur.record := by
    rw [SigParse.Cursor.record, BitVec.mul_comm]
  have head (off : Nat) (inner : off + 8 ≤ 296) :
      readLE m (c.vm + BitVec.ofNat 64 off) 8 = readLE start (c.vm + BitVec.ofNat 64 off) 8 :=
    f.read (env.fixed.1.field off 8 inner)
  have version : readLE m (c.vm + 392) 8 = 0 := by
    have own := fixed3.field 8 8 (by decide)
    rw [BitVec.add_assoc] at own
    exact (f.read own).trans env.legacy.1
  have small := frame.small
  have count := word_nat (n := cur.count) (by have := fits.inside; omega)
  have sepNat := word_nat (n := cur.sep) (by have := fits.cut; omega)
  have capNat := word_nat (n := cur.cap) (by have := fits.room; omega)
  have sizeNat := word_nat (n := script.length) (by omega)
  obtain ⟨t, path, pc1, sp1, g1, t5, t6, t8, t9, t10, t11, t7, t16, mem1⟩ :=
    loadScript (r := r) (env.seat f frame) stack self (paused.words.get rfl)
      ((head 136 (by decide)).trans env.scripts.2) ((head 152 (by decide)).trans env.place.1)
      ((head 128 (by decide)).trans env.scripts.1) ((head 168 (by decide)).trans env.place.2)
      version (by rw [count, word_nat (by have := fits.inside; omega)]; exact fits.inside.1) row
      (span.mono fun _ h => h.1) fits.aligned
      ((by simpa using f.read (own.field 0 8 (by decide)) :
        readLE m cur.record 8 = readLE start cur.record 8).trans one)
      ((f.read (own.field 8 8 (by decide))).trans two)
      ((f.read (own.field 16 8 (by decide))).trans three)
      (by rw [sepNat, sizeNat]; exact fits.cut)
  refine ⟨t, path, pc1, ⟨sp1, g1.trans thread, t10⟩, ⟨by simpa [word] using t9, t11⟩, ⟨t7, t16⟩, ?_,
    mem1 ▸ paused, mem1 ▸ tables⟩
  have rest : (script.drop cur.sep).length = script.length - cur.sep := List.length_drop
  have cut := fits.cut
  have cap := fits.room
  refine ⟨t.regs 5, cur.cap - cur.sep, rfl, ?_, ?_, ?_⟩
  · rw [t6, rest, word, word, word, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) cut]
  · rw [t8, word, word, word, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
  rw [Execute.slice_start (by omega) (by omega)] at t5
  rw [mem1]
  have slice : Span (fun x => p.readable x ∧ I x) (t.regs 5) (script.length - cur.sep) ∧
      Deletion.Stored (t.regs 5) (script.drop cur.sep) m := by
    by_cases end_ : cur.sep = cur.cap
    · have none : script.length - cur.sep = 0 := by omega
      refine ⟨by rw [none]; exact ⟨(t.regs 5).isLt.le, fun j no => absurd no (Nat.not_lt_zero _)⟩,
        fun j no => ?_⟩
      omega
    have differ : word cur.sep ≠ word cur.cap := fun eq => end_ (by
      have := congrArg BitVec.toNat eq
      omega)
    rw [ite_eq_right differ] at t5
    rw [t5]
    have inner := env.code.1.field cur.sep (script.length - cur.sep) (by omega)
    refine ⟨inner, fun j hj => ?_⟩
    rw [rest] at hj
    refine (f.same _ (inner.2 j hj).2).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (env.code.2 _ (by omega)).trans (by simp)
  refine ⟨?_, slice.2, fun rec one => ?_, by omega, by omega⟩
  · rw [rest]
    exact Source.input f (slice.1.mono fun _ h => h.1) (slice.1.mono fun _ h => h.2)
  rw [rest]
  exact fun j hj => (tables.blocks rec one).own.apart _ (slice.1.2 j hj).2

/-- One pass of the loop. -/
theorem Removing.pass (at_ : Removing p H I sp depth c flags start keys sigs recs cost i code s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (all : recs.length = c.sigs.length) (order : c.sigs.reverse[i]? = some x)
    (room : cost + Removal.callCost H code x.bytes ≤ H.room start)
    (moves : Moves p lib) (alloc : Allocates p lib H) :
    Served p lib (Removing p H I sp depth c flags start keys sigs recs
      (cost + Removal.callCost H code x.bytes) (i + 1)
      (findAndDelete code (pushEncoding x.bytes))) s := by
  obtain ⟨pc, ⟨stack, thread, self⟩, ⟨r9, r11⟩, ⟨r7, r16⟩, ⟨src, cap, r5, r6, r8, coded⟩, paused,
    tables⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread self r9 r11 r7 r16 r5 r6 r8 coded paused tables
  subst pc
  have lt : i < c.sigs.length := by simpa using (List.getElem?_eq_some_iff.mp order).1
  have limit := frame.counts
  obtain ⟨rec, found⟩ : ∃ rec, recs[i]? = some rec :=
    ⟨recs[i], List.getElem?_eq_getElem (by omega)⟩
  have mem := List.mem_of_getElem? found
  have item : x ∈ c.items := by
    have := List.mem_reverse.mp (List.mem_of_getElem? order)
    simp [Call.items, this]
  have at_ := env.items x item
  have held := tables.held i rec x found order
  have block := tables.blocks rec mem
  have span : 8 * i + 8 ≤ 8 * c.sigs.length := by omega
  have cell := tables.sigBlock.own.read.field (8 * i) 8 span
  have apart := (tables.away rec mem).flip
  have slot : DisjointRead sp 520 (sigs + word (8 * i)) 8 :=
    (tables.sigBlock.below paused.lower).flip.field (8 * i) 8 span
  have fits := at_.2.2
  -- The opcode calls removeSignature.
  refine .block (askRemoval (r := r) (sig := x.ptr) (env.seat paused.frame frame) stack r11
    (paused.words.get rfl) (by rw [word_int (by omega), word_int (by omega)]; omega)
    (by
      rw [r9]
      refine ⟨?_, cell⟩
      have := tables.sigBlock.align
      have := cell.1
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega)
    (by rw [r9]; exact tables.cells i rec found) (by rw [r9]; exact slot)
    (by simpa using block.own.read.field 0 24 (by decide)) block.align
    (by simpa using apart.field 0 24 (by decide)) (by simpa using held.slice.1) held.slice.2.1
    held.slice.2.2)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, t10, t11, t12, t13, t14, t15, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 t10 t11 t12 t13 t14 t15 mem1
  subst pc1
  rw [r9] at mem1
  obtain ⟨paused1, spent1⟩ := paused.puts (n := 520)
    (q := (256, word i) :: (344, sigs + word (8 * i)) :: poppedWords c keys sigs) frame mem1 rfl
    (by decide) rfl
  have tables1 := tables.spent paused.lower spent1 (.frame (by decide))
  have coded1 := coded.spent paused.frame.held spent1 (.one (by decide))
  obtain ⟨facts, place⟩ := removal_env env frame paused1.frame at_ coded1
  have used := paused1.grown.room
  refine (Removal.removeSignature_run (c := removalCall sp c.thread src x.ptr cap)
    ⟨rfl, link1, sp1.trans (BitVec.sub_add_cancel _ _).symm, g1.trans thread,
      ⟨t10.trans r5, t11.trans r6, t12.trans r8⟩, ⟨t13, t14⟩⟩ facts place
    (by dsimp only; omega) moves alloc).bind fun ⟨_, r2, m2⟩ done => ?_
  obtain ⟨pc2, sp2, g2, short, len2, bytes2, ⟨cap2, t12, room2, most⟩, own2, origin, step, link⟩ :=
    done
  dsimp only at pc2 sp2 g2 len2 bytes2 t12 own2 origin step link
  -- The rest of the script code is an input of the opcode or a new object.
  have low : sp - word 56 + 56 = sp := BitVec.sub_add_cancel _ _
  obtain ⟨paused2, spent2⟩ := paused1.stepped (k := 56) (top := 32) frame step
    (by have := frame.deep.1; dsimp only at this; omega) (by decide) rfl (by decide)
    (fun i hi => by
      have := link i hi
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this
      change m2 (sp - word 56 + 56 + word i) = m1 (sp - word 56 + 56 + word i) at this
      rwa [low] at this)
  have tables2 := tables1.spent paused1.lower spent2 (.frame (by decide))
  have less : (findAndDelete code (pushEncoding x.bytes)).length ≤ code.length := short
  have coded2 : Scripted p H sp depth recs (r2 10) cap2 (findAndDelete code (pushEncoding x.bytes))
      m2 := by
    refine ⟨⟨own2.mono fun _ h => h.read, ?_, ?_⟩, bytes2, fun q one => ?_, ⟨room2, most⟩,
      less.trans_lt coded.small⟩
    · refine ⟨own2.1, fun j hj => ?_⟩
      rcases origin with same | free
      · rw [same]
        exact (coded1.source.2.1.2 j (hj.trans_le less)).grown spent2.grown
      exact GoHeap.fresh_safe paused1.frame.used.whole (free j hj) (own2.2 j hj).safe.live
    · refine ⟨own2.1, fun j hj => ?_⟩
      rcases origin with same | free
      · rw [same]
        exact coded1.source.2.2.2 j (hj.trans_le less)
      exact paused1.frame.used.free_off paused1.frame.held (free j hj)
    rcases origin with same | free
    · rw [same]
      exact fun j hj => coded1.clear q one j (hj.trans_le less)
    exact (GoHeap.free_apart free ((tables1.blocks q one).own.safe.mono
      fun _ safe => safe.live)).flip
  have back2 : r2 2 = sp := sp2.trans low
  change _ = btcdRV64OpCheckMultiSigBase + 1454 at pc2
  subst pc2
  -- The opcode goes on with it.
  change Served p lib _ _
  refine .block (nextRemoval (r := r2) (env.seat paused2.frame frame) back2 (paused2.words.get rfl)
    (env.flags_now paused2.frame) (Spend.flagWord_separator flags))
    fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, t10, t11, t12', mem3⟩ => ?_
  dsimp only at pc3 sp3 g3 t10 t11 t12' mem3
  subst pc3 mem3
  refine .block (stepRemoval (r := r3) (env.seat paused2.frame frame) sp3 (paused2.words.get rfl)
    (paused2.words.get (off := 344) rfl) (paused2.words.get (off := 256) rfl)
    (paused2.words.get (off := 288) rfl))
    fun ⟨_, r4, m4⟩ ⟨pc4, sp4, g4, t5, t6, t8, t9, t10', t11', t7, t16, mem4⟩ => .done ?_
  dsimp only at pc4 sp4 g4 t5 t6 t8 t9 t10' t11' t7 t16 mem4
  subst mem4
  refine ⟨pc4, ⟨sp4, g4.trans (g3.trans g2), t10'⟩, ⟨t9.trans ?_, t11'.trans (word_succ i)⟩,
    ⟨t7, t16⟩, ⟨r2 10, cap2, t5.trans t10, t6.trans (t11.trans len2), t8.trans (t12'.trans t12),
      coded2⟩, { paused2 with words := paused2.words.pick rfl }, tables2⟩
  rw [BitVec.add_assoc, word, word, Nat.mul_succ, BitVec.ofNat_add]
  rfl

/-- What the removal of the signatures takes from the heap. -/
def removalCost (H : GoHeap) (code : List UInt8) : List (List UInt8) → Nat
  | [] => 0
  | sig :: rest =>
    Removal.callCost H code sig + removalCost H (findAndDelete code (pushEncoding sig)) rest

/-- The loop removes all signatures. -/
theorem Removing.finish {rest : List Item}
    (at_ : Removing p H I sp depth c flags start keys sigs recs cost i code s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (all : recs.length = c.sigs.length) (left : c.sigs.reverse.drop i = rest)
    (within : i ≤ c.sigs.length)
    (room : cost + removalCost H code (rest.map Item.bytes) ≤ H.room start)
    (moves : Moves p lib) (alloc : Allocates p lib H) :
    Served p lib (Removing p H I sp depth c flags start keys sigs recs
      (cost + removalCost H code (rest.map Item.bytes)) c.sigs.length
      ((rest.map Item.bytes).foldl (fun code sig => findAndDelete code (pushEncoding sig)) code))
      s := by
  induction rest generalizing i code cost s with
  | nil =>
    obtain rfl : i = c.sigs.length := by
      have := List.drop_eq_nil_iff.mp left
      rw [List.length_reverse] at this
      omega
    exact .done at_
  | cons x rest ih =>
    have order : c.sigs.reverse[i]? = some x := by
      rw [← List.head?_drop, left]
      rfl
    have next : c.sigs.reverse.drop (i + 1) = rest := by
      rw [← List.tail_drop, left]
      rfl
    have inside : i < c.sigs.length := by simpa using (List.getElem?_eq_some_iff.mp order).1
    simp only [List.map_cons, removalCost, List.foldl_cons, ← Nat.add_assoc] at room ⊢
    exact (at_.pass env frame all order (by omega) moves alloc).bind fun t done =>
      ih done next inside room

end BtcLean.Impl.ISA.RV64.Multisig
