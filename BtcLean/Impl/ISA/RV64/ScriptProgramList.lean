import BtcLean.Impl.ISA.RV64.ScriptHashGrown
import BtcLean.Impl.ISA.RV64.ScriptProgramAppend
import BtcLean.Impl.ISA.RV64.ScriptProgramAsk

/-!
  # verifyWitnessProgram installs the witness script on RV64

  After growslice returns, the function stores the longer script list and
  replaces the stack by the items of the witness below the script.

  Checked claims:
  * Every run returns from setStack with the witness script as the third
    script of the engine.
  * The stack then holds the headers of the other items.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner Replaced replaceRun)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify VerifyTools)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {g sp link vm main wit cap pair q len room : Word} {d e k n : Nat} {m : Memory} {s : State}

/-- The state when setStack has returned. The first memory is the one at the
call to growslice. -/
structure ListedScript (p : Permissions) (H : GoHeap) (sp g : Word) (d : Nat) (I : Word → Prop)
    (vm main wit pair q len room arr : Word) (n : Nat) (m u : Memory) (t : State) : Prop where
  /-- The state after setStack. -/
  back : Replaced p H ⟨sp, d, 424⟩ g I vm main wit arr
    4 q len room n (verify + 850) m u t
  /-- The heap that was spent. -/
  grown : H.Grown (H.charge 96) m t.mem
  /-- The new list can be read and written, and is aligned. -/
  access : Span p.readable arr 96 ∧ Span p.writable arr 96 ∧ arr.toNat % 8 = 0
  /-- It is new. -/
  fresh : (∀ i, i < 96 → ¬H.live m (arr + word i)) ∧ ∀ i, i < 96 → H.live t.mem (arr + word i)
  /-- It starts with the two old headers. -/
  old : ∀ i, i < 48 → t.mem (arr + word i) = m (pair + word i)
  /-- The other fields of the engine are unchanged. -/
  field : ∀ off k, off + k ≤ 440 → off + k ≤ 128 ∨ 152 ≤ off → off + k ≤ 296 ∨ 304 ≤ off →
    readLE t.mem (vm + word off) k = readLE m (vm + word off) k
  /-- The frame keeps its words above the arguments. -/
  slot : ∀ off, off = 0 ∨ 48 ≤ off → off + 8 ≤ 424 →
    readLE t.mem (sp + word off) 8 = readLE m (sp + word off) 8

/-- The count without the script. -/
private theorem dropped (n : Nat) : word (n + 1) + -1 = word n := by
  rw [word, BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The stores to the engine and setStack. The first memory is the one at the
call to growslice, and the second is the one at its return. -/
private theorem listTail {J : Word → Prop} {arr : Word} {r2 : Nat → Word}
    {start u : Memory} (f : GoFrame p H ⟨sp, d, 424⟩ g J start u)
    (tools : VerifyTools p lib H J start e) (own : GoOwned p H ⟨sp, d, 424⟩ J vm 440 u)
    (align : vm.toNat % 8 = 0) (items : GoOwned p H ⟨sp, d, 424⟩ J main (24 * 1003) u)
    (mainAligned : main.toNat % 8 = 0) (list : GoOwned p H ⟨sp, d, 424⟩ J arr 96 u)
    (listAligned : arr.toNat % 8 = 0) (apart : DisjointRead main (24 * 1003) vm 440)
    (listEngine : DisjointRead arr 96 vm 440) (listItems : DisjointRead arr 96 main (24 * 1003))
    (deep : 304 ≤ d) (sp2 : r2 2 = sp) (g2 : r2 27 = g)
    (reply : r2 10 = arr ∧ r2 11 = 3 ∧ r2 12 = 4)
    (known : ∀ off v, off = 0 ∨ 48 ≤ off → off + 8 ≤ 424 → (off, 8, v) ∈ taken link vm wit
      (word (n + 1)) cap q len room →
      readLE u (sp + word off) 8 = v)
    (stack : NewEngine.SliceAt u (vm + 288) main (word k) 1003) (some_ : 0 < k) (few : k ≤ 1000)
      (less : n ≤ 1000)
    (witness : Span J wit (24 * n) ∧ Span p.readable wit (24 * n) ∧ wit.toNat % 8 = 0) :
    CheckedArrives p ⟨verify + 728, r2, u⟩
      (Replaced p H ⟨sp, d, 424⟩ g J vm main wit arr 4 q len room n (verify + 850) start u) := by
  have text {b : Word} {k : Nat} (span : Span J b k) :
      DisjointRead arr 96 b k := fun i hi => list.apart _ (span.2 i hi)
  have code {b : Word} {k : Nat} (span : Span J b k) :
      DisjointRead vm 440 b k := fun i hi => own.apart _ (span.2 i hi)
  have front72 {b : Word} {k : Nat} (h : DisjointRead arr 96 b k) : DisjointRead arr 72 b k := by
    simpa using h.storeField 0 72 (by decide)
  have frame1 : DisjointRead vm 440 sp 424 := by
    simpa [word] using (own.frame f (off := 0) (l := 424) (by dsimp only; omega)).flip
  have frame2 : DisjointRead arr 96 sp 424 := by
    simpa [word] using (list.frame f (off := 0) (l := 424) (by dsimp only; omega)).flip
  have barrier := tools.barrier
  refine follow (appendScript (vm := vm) (arr := arr) (more := 4) (data := q) (len := len)
    (cap := room) (q := wit) (count := word (n + 1)) (room := cap) (tools.code.now f) tools.code.1
    (code tools.code.2.1)
    (front72 (text tools.code.2.1)) (f.held.base f.held.read) f.aligned own.write align
    (front list.write (by decide)) listAligned barrier.2.1 ((f.read barrier.1).trans barrier.2.2)
    ⟨code barrier.1, front72 (text barrier.1)⟩ ⟨frame1, front72 frame2, front72 listEngine⟩ sp2
    reply (known 392 _ (by decide) (by decide) (by simp))
    ⟨known 232 _ (by decide) (by decide) (by simp), known 160 _ (by decide) (by decide) (by simp),
      known 176 _ (by decide) (by decide) (by simp)⟩
    ⟨known 400 _ (by decide) (by decide) (by simp), known 408 _ (by decide) (by decide) (by simp),
      known 416 _ (by decide) (by decide) (by simp)⟩) ?_
  rintro ⟨pc, r3, v⟩ ⟨at3, link3, sp3, g3, b10, b11, b12, b13, mem⟩
  dsimp only at at3 link3 sp3 g3 b10 b11 b12 mem
  subst pc mem
  exact replaceRun (more := 4) (data := q) (len := len) (cap := room) (n := n) f own
    align items mainAligned list apart listEngine listItems deep
    (by dsimp only; omega) tools.set tools.drop tools.nip barrier link3 (by decide) sp3
    (g3.trans g2) b10 b11 (b12.trans (dropped n)) stack some_ few less witness

/-- Every run from the call to growslice returns from setStack with the new
list and the new stack. -/
theorem listScript (ask : AskingScript p H sp g d I vm wit (word (n + 1)) cap link pair q len room
  m s)
    (tools : VerifyTools p lib H I s.mem e)
    (own : GoOwned p H ⟨sp, d, 424⟩ I vm 440 s.mem)
    (align : vm.toNat % 8 = 0)
    (items : GoOwned p H ⟨sp, d, 424⟩ I main
      (24 * 1003) s.mem) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (deep : 304 ≤ d)
    (stack : NewEngine.SliceAt s.mem (vm + 288) main (word k) 1003) (some_ : 0 < k)
      (few : k ≤ 1000) (less : n ≤ 1000)
    (array : Span I pair 48 ∧ Span p.readable pair 48)
    (witness : Span I wit (24 * n) ∧ Span p.readable wit (24 * n) ∧ wit.toNat % 8 = 0)
    (left : H.charge 96 ≤ H.room s.mem)
    (next : ∀ t arr u, ListedScript p H sp g d I vm main wit pair q len room arr n s.mem u t →
      Served p lib post t) : Served p lib post s := by
  have f := ask.frame
  have body := tools.pay.grow
  obtain ⟨pc, r1, m1⟩ := s
  obtain ⟨at1, link1, sp1, g1, ⟨a10, a11, a12, a13, a14⟩, -, -, -, holds, -⟩ := ask
  dsimp only at at1 link1 sp1 g1 a10 a11 a12 a13 a14 holds f body tools own items stack left next
  subst pc
  have area (off size : Nat) (fits : off + size ≤ 424) :
      Span p.writable (sp + word off) size ∧ Span p.readable (sp + word off) size :=
    ⟨f.held.high f.held.write (by dsimp only; omega), f.held.high f.held.read
      (by dsimp only; omega)⟩
  refine tools.grows.enter ⟨rfl, body.2.2, by dsimp only; rw [link1]; decide, ⟨a11, a12, a13⟩,
    ⟨a14, tools.desc.2.2⟩, tools.desc.1, ?_, ?_, ?_⟩ left ?_
  · dsimp only
    rw [a10, sp1]
    exact ⟨array.1.mono f.safe, array.2⟩
  · dsimp only
    rw [sp1]
    exact area 8 40 (by decide)
  · dsimp only
    rw [a10, sp1]
    exact f.apart array.1 (by dsimp only; omega)
  rintro ⟨pc, r2, u⟩ reply
  have at2 := reply.pc.trans link1
  have sp2 := reply.stack.trans sp1
  have g2 := reply.thread.trans g1
  have size := reply.size
  obtain ⟨wide, slot⟩ := ScriptHash.grownStep f (by dsimp only; omega) sp1 reply
  have copied := reply.copied
  dsimp only at at2 sp2 g2 size copied
  rw [a10] at copied
  subst pc
  have field (off k : Nat) (fits : off + k ≤ 440) :
      readLE u (vm + word off) k = readLE m1 (vm + word off) k :=
    wide.read ⟨(own.read.field off k fits).1, fun i hi => ⟨(own.read.field off k fits).2 i hi,
      (own.off.field off k fits).2 i hi, (own.safe.field off k fits).2 i hi⟩⟩
  have f2 := GoFrame.stepped f wide
  have own2 := own.after wide.grown
  have items2 := items.after wide.grown
  have list2 := GoOwned.fresh f reply.read reply.write reply.fresh reply.live
  have listEngine := own.miss reply.fresh
  have listItems := items.miss reply.fresh
  have listAligned := reply.aligned
  have free := reply.fresh
  have live := reply.live
  dsimp only at list2 listEngine listItems listAligned free live
  generalize arrIs : r2 10 = arr at *
  have words : ∀ off v, off = 0 ∨ 48 ≤ off → off + 8 ≤ 424 →
      (off, 8, v) ∈ taken link vm wit (word (n + 1)) cap q len room → readLE u (sp + word off) 8 =
        v :=
    fun off v low fits mem => by
      have h := holds (off, 8, v) mem
      dsimp only at h
      exact (slot off low fits).trans h
  have stack2 : NewEngine.SliceAt u (vm + 288) main (word k) 1003 := by
    simp only [NewEngine.SliceAt, BitVec.add_assoc] at stack ⊢
    have s0 := field 288 8 (by decide)
    have s1 := field 296 8 (by decide)
    have s2 := field 304 8 (by decide)
    refine ⟨?_, s1.trans stack.2.1, s2.trans stack.2.2⟩
    exact s0.trans stack.1
  have run := listTail (J := I) (link := link) (cap := cap) (k := k)
    (arr := arr) (q := q) (len := len) (room := room) (n := n) (wit := wit) f2 tools own2 align
    items2 mainAligned list2 listAligned apart listEngine listItems deep sp2 g2 ⟨arrIs, size⟩
    words stack2 some_ few less witness
  refine Served.block run fun t done => ?_
  exact next t arr u ⟨done, by simpa using wide.grown.trans done.grown,
    ⟨list2.read, list2.write, listAligned⟩, ⟨free, fun i hi => done.grown.live _ (live i hi)⟩,
    fun i hi => (done.old i hi).trans (copied i hi),
    fun off k fits x1 x2 => (done.field off k fits x1 x2).trans (field off k fits),
    fun off low fits => (done.slot off low fits).trans (slot off low fits)⟩

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
