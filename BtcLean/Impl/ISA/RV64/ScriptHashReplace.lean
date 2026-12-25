import BtcLean.Impl.ISA.RV64.SavedStackSet
import BtcLean.Impl.ISA.RV64.ScriptHashAppend
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

/-!
  # The longer script list and the new stack on RV64

  Step for P2SH and verifyWitnessProgram for a witness key hash both store a
  list of three scripts in the engine and then call setStack. This is the part
  after those stores, for any frame that is large enough.

  Checked claims:
  * Every run returns with the third script in the list.
  * The stack then holds the given headers.
  * The rest of the engine and the frame of the caller are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {m heap : Memory}
  {vm main q data len cap g arr more : Word} {n k : Nat}

/-- Steps that spare the inputs and the runtime's records keep the frame. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.quiet {start : Memory} (f : GoFrame p H a g I start m)
    (records : ∀ x, H.records x → heap x = m x) (same : ∀ x, I x → heap x = m x) :
    GoFrame p H a g I start heap ∧ H.Grown 0 m heap := by
  have grown : H.Grown 0 m heap := .plain records
  exact ⟨{ f with
    used := ⟨⟨f.used.area.1, fun i hi => (f.used.area.2 i hi).grown grown⟩,
      fun x low high => grown.live x (f.used.whole x low high)⟩
    same := fun x mem => (same x mem).trans (f.same x mem)
    safe := fun x mem => (f.safe x mem).grown grown }, grown⟩

/-- The runtime's records lie outside every object of the routine. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.records {o x : Word} {size : Nat}
    (own : GoOwned p H a I o size m) (mine : H.records x) : size ≤ (x - o).toNat := by
  by_contra! inside
  have bad := (own.safe.2 _ inside).user
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad mine

/-- A range outside the area misses the frames of a callee. -/
theorem belowFrame {b : Word} {k size deep : Nat} (held : StackArea.Held p H a)
    (span : Span a.Off b k) (room : deep ≤ a.depth) (fits : size ≤ deep + a.top) :
    DisjointRead (a.sp - word deep) size b k :=
  fun i hi => held.off_low (span.2 i hi) room fits
/-- The state after setStack returns. -/
structure Replaced (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm main q arr more data len cap : Word) (n : Nat) (link : Word) (start u : Memory)
    (t : State) : Prop where
  /-- The caller continues. -/
  pc : t.pc = link
  /-- Its stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The frame of the caller. -/
  frame : GoFrame p H a g I start t.mem
  /-- No heap is spent. -/
  grown : H.Grown 0 u t.mem
  /-- The header of the script list. -/
  list : readLE t.mem (vm + word 128) 8 = arr ∧ readLE t.mem (vm + word 136) 8 = 3 ∧
    readLE t.mem (vm + word 144) 8 = more
  /-- The header of the third script. -/
  last : readLE t.mem (arr + word 48) 8 = data ∧ readLE t.mem (arr + word 56) 8 = len ∧
    readLE t.mem (arr + word 64) 8 = cap
  /-- The first two headers are unchanged. -/
  old : ∀ i, i < 48 → t.mem (arr + word i) = u (arr + word i)
  /-- The new depth of the stack. -/
  count : readLE t.mem (vm + 288 + 8) 8 = word n
  /-- The headers on the stack. -/
  placed : Placed start t.mem main q n
  /-- The other fields of the engine are unchanged. -/
  field : ∀ off k, off + k ≤ 440 → off + k ≤ 128 ∨ 152 ≤ off → off + k ≤ 296 ∨ 304 ≤ off →
    readLE t.mem (vm + word off) k = readLE u (vm + word off) k
  /-- The frame keeps its words above the arguments. -/
  slot : ∀ off, off = 0 ∨ 48 ≤ off → off + 8 ≤ a.top →
    readLE t.mem (a.sp + word off) 8 = readLE u (a.sp + word off) 8

/-- Every run of setStack behind the stores to the list returns with both in
place. -/
theorem replaceRun {start u : Memory} {r3 : Nat → Word} {link : Word}
    (f : GoFrame p H a g I start u)
    (own : GoOwned p H a I vm 440 u) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) u) (mainAligned : main.toNat % 8 = 0)
    (list : GoOwned p H a I arr 96 u)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (listEngine : DisjointRead arr 96 vm 440) (listItems : DisjointRead arr 96 main (24 * 1003))
    (deep : 304 ≤ a.depth) (slots : 32 ≤ a.top)
    (set : Linked p I start (btcdRV64SetStackBase, btcdRV64SetStack))
    (drop : Linked p I start (btcdRV64DropNBase, btcdRV64DropN))
    (nip : Linked p I start (btcdRV64NipNBase, btcdRV64NipN))
    (barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
      readLE start btcdRV64Barrier 4 = 0)
    (link3 : r3 1 = link) (evenLink : link &&& ~~~1 = link) (sp3 : r3 2 = a.sp) (g3 : r3 27 = g)
    (b10 : r3 10 = vm + 288) (b11 : r3 11 = q) (b12 : r3 12 = word n)
    (stack : SliceAt u (vm + 288) main (word k) 1003) (some_ : 0 < k) (old : k ≤ 1000)
    (few : n ≤ 1000) (source : Span I q (24 * n) ∧ Span p.readable q (24 * n) ∧ q.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64SetStackBase, r3, appended u vm arr more data len cap⟩
      (Replaced p H a g I vm main q arr more data len cap n link start u) := by
  have code {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => own.apart _ (span.2 i hi)
  have front72 {b : Word} {k : Nat} (h : DisjointRead arr 96 b k) : DisjointRead arr 72 b k := by
    simpa using h.storeField 0 72 (by decide)
  obtain ⟨v, mem⟩ : ∃ v, v = appended u vm arr more data len cap := ⟨_, rfl⟩
  rw [← mem]
  have byte (x : Word) (far : 440 ≤ (x - vm).toNat) (miss : 24 ≤ (x - (arr + word 48)).toNat) :
      v x = u x := by
    rw [mem]
    have one : Changes [(vm, 440), (arr + word 48, 24)] u
        (appended u vm arr more data len cap) := by
      have engine : (vm, 440) ∈ [(vm, 440), (arr + word 48, 24)] := List.mem_cons_self
      have second : (arr + word 48, 24) ∈ [(vm, 440), (arr + word 48, 24)] :=
        List.mem_cons_of_mem _ (by simp)
      refine .trans ?_ (.store second (off := 0) (by decide) (BitVec.add_zero _).symm _ _)
      refine .trans ?_ (.store second (off := 16) (by decide) (BitVec.add_assoc arr 48 16).symm _ _)
      refine .trans ?_ (.store second (off := 8) (by decide) (BitVec.add_assoc arr 48 8).symm _ _)
      refine .trans ?_ (.store engine (off := 136) (by decide) rfl _ _)
      refine .trans ?_ (.store engine (off := 128) (by decide) rfl _ _)
      exact .store engine (off := 144) (by decide) rfl _ _
    refine one x fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact far
    exact miss
  have small {x : Word} (h : 96 ≤ (x - arr).toNat) : 24 ≤ (x - (arr + word 48)).toNat := by
    rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨f3, grown3⟩ := f.quiet
    (fun x mine => byte x (own.records mine) (small (list.records mine)))
    fun x mem => byte x (own.apart x mem) (small (list.apart x mem))
  have down : a.sp - word 304 + 304 = a.sp := BitVec.sub_add_cancel _ _
  have low := f.held.deep
  have base : (a.sp - word 304).toNat = a.sp.toNat - 304 := StackArea.below_nat (by omega)
  have write := f.held.low (k := 304) (n := 336) f.held.write deep (by omega)
  have reads := f.held.low (k := 304) (n := 336) f.held.read deep (by omega)
  have align3 : (a.sp - word 304).toNat % 8 = 0 := by have := f.aligned; omega
  have below336 {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 304) 336 b k := belowFrame f.held span deep (by omega)
  have below208 {b : Word} {k : Nat} (span : Span a.Off b k) :
      DisjointRead (a.sp - word 304) 208 b k := belowFrame f.held span deep (by omega)
  have off {b : Word} {k : Nat} (span : Span I b k) : Span a.Off b k := span.mono f.off
  have length {b : Word} {k : Nat} (h : DisjointRead vm 440 b k) :
      DisjointRead (vm + 288 + 8) 8 b k := by
    rw [BitVec.add_assoc]
    exact h.storeField 296 8 (by decide)
  have even : (vm + 288).toNat % 8 = 0 := by
    have := own.read.1
    rw [BitVec.toNat_add]
    change (vm.toNat + 288) % 2 ^ 64 % 8 = 0
    omega
  have engine := own.read.field 288 24 (by decide)
  have engineOff := own.off.field 288 24 (by decide)
  have headers : 24 * k ≤ 24 * 1003 := by omega
  have site : Site p (a.sp - word 304) (vm + 288) main (r3 27) k := by
    rw [g3]
    refine ⟨drop.1, ⟨below208 (off drop.2.1), length (code drop.2.1)⟩, nip.1,
      ⟨below208 (off nip.2.1), length (code nip.2.1)⟩, front write (by decide),
      front reads (by decide), align3, ⟨⟨f.guard.1, f.guard.2.1⟩, below208 (off f.guard.2.2),
        length (code f.guard.2.2)⟩, ⟨engine, even, ?_⟩, below208 engineOff,
      ⟨front items.read headers, mainAligned⟩, below208 (front items.off headers)⟩
    exact Spend.rvSlot (off := 8) (own.write.field 288 24 (by decide)) even (by decide) (by decide)
      (by decide)
  have fixed3 {b : Word} {k : Nat} (span : Span I b k) : readLE v b k = readLE start b k :=
    f3.read span
  have loaded3 {t : Word × Array (BitVec 8)} (l : Linked p I start t) : Mapped t.1 t.2 v := l.now f3
  have byteEngine (off k : Nat) (fits : off + k ≤ 440) (far : off + k ≤ 128 ∨ 152 ≤ off) :
      readLE v (vm + word off) k = readLE u (vm + word off) k := by
    rw [mem]
    have gap := (front72 listEngine).field off k fits
    have away (d : Nat) (hd : d + 8 ≤ off ∨ off + k ≤ d) (hd2 : d + 8 ≤ 440) :
        DisjointRead (vm + BitVec.ofNat 64 d) 8 (vm + word off) k := by
      intro i hi
      have := own.read.1
      rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    exact ((gap.storeField 48 8 (by decide)).read_store _ _).trans
      (((gap.storeField 64 8 (by decide)).read_store _ _).trans
      (((gap.storeField 56 8 (by decide)).read_store _ _).trans
      (((away 136 (by omega) (by decide)).read_store _ _).trans
      (((away 128 (by omega) (by decide)).read_store _ _).trans
      ((away 144 (by omega) (by decide)).read_store _ _)))))
  have itemsText {b : Word} {k : Nat} (span : Span I b k) : DisjointRead main (24 * n) b k := by
    have h : DisjointRead main (24 * 1003) b k := fun i hi => items.apart _ (span.2 i hi)
    simpa using h.storeField 0 (24 * n) (by omega)
  have itemsEngine : DisjointRead main (24 * n) vm 440 := by
    simpa using apart.storeField 0 (24 * n) (by omega)
  have s0 := byteEngine 288 8 (by decide) (by decide)
  have s1 := byteEngine 296 8 (by decide) (by decide)
  have s2 := byteEngine 304 8 (by decide) (by decide)
  obtain ⟨k0, k1, k2⟩ := stack
  simp only [BitVec.add_assoc] at k0 k1 k2
  refine follow (setStack_run (w := a.sp - word 304) (k := k) (n := n) (q := main)
    (data := q) (cap := 1003) (loaded3 set) set.1 site (loaded3 drop) (loaded3 nip)
    (below336 (off set.2.1)) (below336 (off drop.2.1)) (below336 (off nip.2.1))
    (sp3.trans down.symm) b10 b11 b12 write reads ?_ ?_ ?_ some_ old (by omega) ?_ ?_
    (below336 engineOff) barrier.2.1 ((fixed3 barrier.1).trans barrier.2.2) source.2.1 source.2.2
    (front items.write (by omega)) ?_ ?_ ?_ ?_ ?_) ?_
  · rw [g3]
    exact below336 (off f.guard.2.2)
  · rw [g3, fixed3 f.guard.2.2, BitVec.toNat_add, base]
    have := f.bound
    have := a.sp.isLt
    change _ < (a.sp.toNat - 304 + 128) % 2 ^ 64
    omega
  · rw [link3]
    exact evenLink
  · exact few.trans (by decide)
  · simp only [BitVec.add_assoc]
    refine ⟨?_, s1.trans k1, s2.trans k2⟩
    exact s0.trans k0
  · exact ⟨itemsText set.2.1, length (code set.2.1)⟩
  · exact ⟨below336 (off barrier.1), itemsText barrier.1, length (code barrier.1)⟩
  · exact itemsEngine.field 288 24 (by decide)
  · exact (below336 (front items.off (by omega))).flip
  · exact ⟨below336 (off source.1), itemsText source.1, length (code source.1)⟩
  rintro ⟨pc, r4, z⟩ ⟨at4, sp4, g4, count, rest, placed, outerZ⟩
  dsimp only at at4 sp4 g4 count rest placed outerZ
  rw [link3] at at4
  rw [down] at sp4 outerZ
  subst pc
  have byteZ (x : Word) (away : a.Off x) (far : 440 ≤ (x - vm).toNat)
      (miss : 24 * n ≤ (x - main).toNat) : z x = v x := by
    have at_ {b : Word} {size : Nat} (h : size ≤ (x - b).toNat) : DisjointRead b size x 1 := by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using h
    have same := rest x 1 (at_ (f.held.off_low away deep (by omega))) (length (at_ far)) (at_ miss)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  have big {x : Word} (h : 24 * 1003 ≤ (x - main).toNat) : 24 * n ≤ (x - main).toNat := by omega
  obtain ⟨f4, grown4⟩ := f3.quiet
    (fun x mine => byteZ x (f.held.records x mine) (own.records mine) (big (items.records mine)))
    fun x mem => byteZ x (f.off x mem) (own.apart x mem) (big (items.apart x mem))
  have slotZ (off : Nat) (low : off = 0 ∨ 48 ≤ off) (fits : off + 8 ≤ a.top) :
      readLE z (a.sp + word off) 8 = readLE u (a.sp + word off) 8 := by
    have clear (low : 48 ≤ off) :
        DisjointRead (a.sp - word 304) 336 (a.sp + word off) 8 := by
      have := f.held.base f.held.read |>.1
      intro i hi
      rw [BitVec.toNat_sub, base, BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
    have engine := own.frame f (off := off) (l := 8) (by omega) |>.flip
    have headers : DisjointRead main (24 * n) (a.sp + word off) 8 := by
      simpa using (items.frame f (off := off) (l := 8) (by omega)).flip.storeField 0 (24 * n)
        (by omega)
    have same : readLE z (a.sp + word off) 8 = readLE v (a.sp + word off) 8 := by
      rcases low with rfl | low
      · simpa [word] using outerZ
      exact rest _ _ (clear low) (length engine) headers
    refine same.trans ?_
    exact Taproot.read_kept (P := fun x => 440 ≤ (x - vm).toNat ∧ 96 ≤ (x - arr).toNat)
      (fun x mem => byte x mem.1 (small mem.2))
      ⟨((f.held.base f.held.read).field off 8 fits).1, fun i hi => ⟨engine i hi, by
        have h := (list.frame f (off := off) (l := 8) (by omega)).flip
        exact h i hi⟩⟩
  have fieldZ (off k : Nat) (fits : off + k ≤ 440) (far : off + k ≤ 296 ∨ 304 ≤ off) :
      readLE z (vm + word off) k = readLE v (vm + word off) k := by
    refine rest _ _ (below336 (own.off.field off k fits)) (fun i hi => ?_)
      (itemsEngine.field off k fits)
    have := own.read.1
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show BitVec.toNat (288 : Word) = 288 from rfl, show BitVec.toNat (8 : Word) = 8 from rfl]
    omega
  have listZ (off : Nat) (fits : off + 8 ≤ 96) :
      readLE z (arr + word off) 8 = readLE v (arr + word off) 8 := by
    have headers : DisjointRead main (24 * n) arr 96 := by
      simpa using listItems.flip.storeField 0 (24 * n) (by omega)
    exact rest _ _ (below336 (list.off.field off 8 fits))
      (length (listEngine.flip.field off 8 fits)) (headers.field off 8 fits)
  have entry (d : Nat) (fits : d + 8 ≤ 440) : DisjointRead arr 96 (vm + word d) 8 :=
    listEngine.field d 8 fits
  have v0 : readLE v (vm + word 128) 8 = arr := by
    have gap := entry 128 (by decide)
    rw [mem]
    refine ((gap.storeField 48 8 (by decide)).read_store _ _).trans
      (((gap.storeField 64 8 (by decide)).read_store _ _).trans
      (((gap.storeField 56 8 (by decide)).read_store _ _).trans ?_))
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  have v1 : readLE v (vm + word 136) 8 = 3 := by
    have gap := entry 136 (by decide)
    rw [mem]
    refine ((gap.storeField 48 8 (by decide)).read_store _ _).trans
      (((gap.storeField 64 8 (by decide)).read_store _ _).trans
      (((gap.storeField 56 8 (by decide)).read_store _ _).trans ?_))
    simp (disch := decide) only [Scan.read_eight, word, BitVec.ofNat_eq_ofNat]
  have v2 : readLE v (vm + word 144) 8 = more := by
    have gap := entry 144 (by decide)
    rw [mem]
    refine ((gap.storeField 48 8 (by decide)).read_store _ _).trans
      (((gap.storeField 64 8 (by decide)).read_store _ _).trans
      (((gap.storeField 56 8 (by decide)).read_store _ _).trans ?_))
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  have e0 : readLE v (arr + word 48) 8 = data := by
    rw [mem]
    exact Scan.read_eight ..
  have e1 : readLE v (arr + word 56) 8 = len := by
    rw [mem, appended]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  have e2 : readLE v (arr + word 64) 8 = cap := by
    rw [mem, appended]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, word,
      BitVec.ofNat_eq_ofNat]
  refine ⟨_, .refl, rfl, sp4, g4.trans g3, f4, by simpa using grown3.trans grown4,
    ⟨(fieldZ 128 8 (by decide) (by decide)).trans v0,
      (fieldZ 136 8 (by decide) (by decide)).trans v1,
      (fieldZ 144 8 (by decide) (by decide)).trans v2⟩,
    ⟨(listZ 48 (by decide)).trans e0, (listZ 56 (by decide)).trans e1,
      (listZ 64 (by decide)).trans e2⟩,
    fun i hi => ?_, count, fun j lt x mem' => ?_,
    fun off k fits x1 x2 => (fieldZ off k fits x2).trans (byteEngine off k fits x1), slotZ⟩
  · have far := listEngine.flip i (by omega)
    have inside : 24 ≤ (arr + word i - (arr + word 48)).toNat := by
      rw [← BitVec.sub_sub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_sub, word, word,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    exact (byteZ _ (list.off.2 i (by omega)) far (big (listItems.flip i (by omega)))).trans
      (byte _ far inside)
  obtain ⟨fits, -, eq⟩ := small_x mem'
  have e : q + word (24 * j) + x = q + word (24 * j + x.toNat) := by
    conv_lhs => rw [eq]
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  have h := placed j lt x mem'
  rw [e] at h ⊢
  exact h.trans (fixed3 (source.1.field _ 8 (by omega)))

end BtcLean.Impl.ISA.RV64.ScriptHash
