import BtcLean.Impl.ISA.RV64.LoopParse
import BtcLean.Impl.ISA.RV64.ScriptHashAppend

/-!
  # Step adds the redeem script to the list on RV64

  The list of scripts is full, so Step asks growslice for a longer one. It
  stores the header of the redeem script behind the two old ones.

  Checked claims:
  * Each run reaches setStack with the saved items below the redeem script.
  * The engine has a new list with the redeem script at the index 2.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SavedStack (front)
open BtcLean.Impl.ISA.RV64.ScriptHash (growCall restoreCall)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {r : Nat → Word}
  {link back q : Word} {x : Item} {rest : List Item} {cost : Nat}

/-- The stores change the header of the list and the new array. -/
theorem appended_changes (m : Memory) (vm arr more data len cap : Word) :
    ∃ mid, Changes [(vm + 128, 24)] m mid ∧
      Changes [(arr, 96)] mid (ScriptHash.appended m vm arr more data len cap) := by
  refine ⟨storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144) more) (vm + 128) arr) (vm + 136) 3,
    ((Changes.store (.head _) (off := 16) (by decide) ?_ _ _).trans
      (Changes.store (.head _) (off := 0) (by decide) ?_ _ _)).trans
      (Changes.store (.head _) (off := 8) (by decide) ?_ _ _),
    ((Changes.store (.head _) (off := 56) (by decide) rfl _ _).trans
      (Changes.store (.head _) (off := 64) (by decide) rfl _ _)).trans
      (Changes.store (.head _) (off := 48) (by decide) rfl _ _)⟩
  · rw [BitVec.add_assoc]; rfl
  · exact (BitVec.add_zero _).symm
  · rw [BitVec.add_assoc]; rfl

/-- The three words of the new entry. -/
theorem entry_reads (m : Memory) (arr data len cap : Word) :
    SliceAt (storeLE 8 (storeLE 8 (storeLE 8 m (arr + 56) len) (arr + 64) cap) (arr + 48) data)
      (arr + word 48) data len cap := by
  unfold SliceAt
  rw [show arr + word 48 + 8 = arr + 56 by rw [BitVec.add_assoc]; rfl,
    show arr + word 48 + 16 = arr + 64 by rw [BitVec.add_assoc]; rfl,
    show arr + word 48 = arr + 48 from rfl, show arr + 48 + 0 = arr + 48 from BitVec.add_zero _]
  refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩ <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- The stores to the new array keep the engine. -/
theorem entry_apart {vm arr : Word} (apart : DisjointRead arr 96 vm 440) (m : Memory)
    (data len cap : Word) (k : Nat) (inner : k + 8 ≤ 440) :
    readLE (storeLE 8 (storeLE 8 (storeLE 8 m (arr + 56) len) (arr + 64) cap) (arr + 48) data)
      (vm + word k) 8 = readLE m (vm + word k) 8 :=
  (((apart.storeField 48 8 (by decide)).field k 8 inner).read_store _ _).trans
    ((((apart.storeField 64 8 (by decide)).field k 8 inner).read_store _ _).trans
      (((apart.storeField 56 8 (by decide)).field k 8 inner).read_store _ _))

/-- The header of the list and the new entry. -/
theorem appended_reads {vm arr more data len cap : Word} (m : Memory)
    (apart : DisjointRead arr 96 vm 440) :
    readLE (ScriptHash.appended m vm arr more data len cap) (vm + word 128) 8 = arr ∧
      readLE (ScriptHash.appended m vm arr more data len cap) (vm + word 136) 8 = 3 ∧
      readLE (ScriptHash.appended m vm arr more data len cap) (vm + word 144) 8 = more ∧
      SliceAt (ScriptHash.appended m vm arr more data len cap) (arr + word 48) data len cap := by
  unfold ScriptHash.appended
  refine ⟨?_, ?_, ?_, entry_reads _ _ _ _ _⟩
  · rw [entry_apart apart _ _ _ _ 128 (by decide)]
    simp (disch := decide) only [word, DisjointRead.read_field, Scan.read_eight,
      BitVec.ofNat_eq_ofNat]
  · rw [entry_apart apart _ _ _ _ 136 (by decide)]
    exact Scan.read_eight _ _ _
  · rw [entry_apart apart _ _ _ _ 144 (by decide)]
    simp (disch := decide) only [word, DisjointRead.read_field, Scan.read_eight,
      BitVec.ofNat_eq_ofNat]

/-- Step calls setStack. The engine has a longer list of scripts. -/
structure Longer (j : Job) (w : Turn) (back link q : Word) (x : Item) (rest : List Item)
    (cost : Nat) (m heap : Memory) (arr : Word) (t : State) : Prop where
  /-- Execution is at the entry of setStack. -/
  pc : t.pc = btcdRV64SetStackBase
  /-- The return address. -/
  ret : t.regs 1 = btcdRV64EngineStepBase + 652
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp - word 256
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The main stack and the saved items without the redeem script. -/
  args : t.regs 10 = j.pl.vm + 288 ∧ t.regs 11 = q ∧ t.regs 12 = word rest.length
  /-- What Step needs later. -/
  middle : Middle j w back link q (x :: rest) (cost + j.H.charge 96) m t.mem
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp [(j.pl.vm + 128, 24)] (j.H.charge 96) heap t.mem
  /-- The new list. It has space for one more script. -/
  list : readLE t.mem (j.pl.vm + 128) 8 = arr ∧ readLE t.mem (j.pl.vm + 136) 8 = 3 ∧
    readLE t.mem (j.pl.vm + 144) 8 = 4
  /-- The new array. -/
  array : GoOwned j.p j.H w.a w.I arr 96 t.mem
  /-- It was free at the end of the output script. -/
  fresh : ∀ i < 96, ¬j.H.live m (arr + word i)
  /-- It is aligned. -/
  lined : arr.toNat % 8 = 0
  /-- The header of the redeem script. -/
  entry : SliceAt t.mem (arr + word 48) x.ptr (word x.bytes.length) (word x.cap)

/-- From the check of the redeem script to the call of setStack. -/
theorem Checked.lists {t0 : State} (h : Checked j w back link q x rest cost m heap t0)
    (code : ∀ v m, j.extra v.I m → RedeemCode (ground j v m) lib)
    (records : Span (Multisig.Seen j.p w.I) j.pl.table 48)
    (list : readLE t0.mem (j.pl.vm + 128) 8 = j.pl.table ∧
      readLE t0.mem (j.pl.vm + 136) 8 = 2 ∧ readLE t0.mem (j.pl.vm + 144) 8 = 2)
    (room : j.H.charge 96 ≤ j.H.room t0.mem) :
    Served j.p lib (fun t => ∃ arr,
      Longer j w back link q x rest (cost + j.fee) m t0.mem arr t) t0 := by
  obtain ⟨pc, r, m0⟩ := t0
  obtain ⟨pc0, sp0, g0, nil0, M, _, header⟩ := h
  dsimp only at pc0 sp0 g0 nil0 M header list room
  subst pc0
  have same := (M.ready.stretch (turn_spent (w := w) M.spent)).1
  have extra := j.steady _ _ _ m0 M.ready.extra fun x mem => ⟨mem, same x mem⟩
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have C : RedeemCode (ground j v m0) lib := code v m0 extra
  obtain ⟨read, write, lined⟩ := M.frames.spans
  have low : GoFrame j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 296⟩ w.g w.I m0 m0 :=
    M.frames.lower
  refine Served.block (growCall M.frames.step.2.2 M.frames.step.1 C.growJump.2.2 C.growJump.1
    read lined M.frames.engine.1 M.frames.engine.2.2 sp0 nil0 M.keeps.2.2 list)
    fun ⟨pc1, r1, m1⟩ ⟨pc1, link1, sp1, g1, a10, a11, a12, a13, a14, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 a10 a11 a12 a13 a14 mem1
  subst pc1 mem1
  have g1 := g1.trans g0
  have area (off size : Nat) (fits : off + size ≤ 296) :
      Span j.p.writable (w.a.sp - word 256 + word off) size ∧
        Span j.p.readable (w.a.sp - word 256 + word off) size :=
    ⟨low.held.high low.held.write (by dsimp only; omega),
      low.held.high low.held.read (by dsimp only; omega)⟩
  have table : Span w.I j.pl.table 48 := records.mono fun _ s => s.2
  refine C.grow.enter ⟨rfl, C.growCode.2.2, by dsimp only; rw [link1]; decide, ⟨a11, a12, a13⟩,
    ⟨a14, C.type.2.2⟩, C.type.1, ?_, ?_, ?_⟩ room fun ⟨pc2, r2, u⟩ reply => ?_
  · dsimp only
    rw [a10, sp1]
    exact ⟨table.mono low.safe, records.mono fun _ s => s.1⟩
  · dsimp only
    rw [sp1]
    exact area 8 40 (by decide)
  · dsimp only
    rw [a10, sp1]
    exact low.apart table (show 8 + 40 ≤ 296 by decide)
  have pc2 := reply.pc.trans link1
  have sp2 := reply.stack.trans sp1
  have g2 := reply.thread.trans g1
  have size := reply.size
  have aligned := reply.aligned
  have grew : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: []) (j.H.charge 96)
      m1 u := by
    refine ⟨reply.grown, fun y safe out => reply.kept y ?_ ?_⟩ <;> dsimp only <;> rw [sp1]
    · exact safe
    · exact out _ (.head _)
  have mine : GoOwned j.p j.H w.a w.I (r2 10) 96 u :=
    GoOwned.fresh M.frames.frame reply.read reply.write reply.fresh reply.live
  have free : ∀ i < 96, ¬j.H.live m1 (r2 10 + word i) := reply.fresh
  dsimp only at pc2 sp2 g2 size aligned
  subst pc2
  generalize arrIs : r2 10 = arr at *
  have M2 := M.called grew nofun
  have engine : DisjointRead arr 96 j.pl.vm 440 :=
    GoHeap.free_apart free ((M.ready.holds.engine_live M.ready.frame).mono
      fun y live => M.spent.grown.live y live)
  have keep (o : Nat) (fits : o + 8 ≤ 296) (gap : 48 ≤ o) :
      readLE u (w.a.sp - word 256 + word o) 8 = readLE m1 (w.a.sp - word 256 + word o) 8 :=
    grew.read (low.slot fits) (.single (low.clear (off := o) (l := 8) (n := 40) (by omega) fits
      (show 8 + 40 ≤ 296 by decide)))
  have front72 {b : Word} {k : Nat} (h : DisjointRead arr 96 b k) : DisjointRead arr 72 b k := by
    simpa using h.storeField 0 72 (by decide)
  have text {b : Word} {k : Nat} (span : Span w.I b k) : DisjointRead arr 72 b k :=
    front72 fun i lt => mine.apart _ (span.2 i lt)
  have listOwn : GoOwned j.p j.H w.a w.I (j.pl.vm + 128) 24 u :=
    ((M.ready.late_own _ (.head _)).after M.spent.grown).after grew.grown
  have few : rest.length + 1 ≤ 1000 := by simpa using M.saved.stack.2.1
  have away : DisjointRead arr 72 (w.a.sp - word 256) 296 := by
    have := (mine.off.mono fun y off => (off : w.a.Off y))
    exact front72 (M2.frames.frame.held.apart_low this M.frames.area.1 (n := 296)
      (by have := M.frames.area.2; omega)).flip
  refine Served.block (restoreCall (n := rest.length) (q := q) (room := word (rest.length + 1))
    M2.frames.step.2.2 M2.frames.step.1 (codeAway M2.frames.engine.2.1 M2.frames.step.1.2)
    (text M2.frames.step.2.1) read lined M2.frames.engine.1 M2.frames.engine.2.1
    M2.frames.engine.2.2 (front mine.write (by decide)) aligned M2.frames.barrier.1
    M2.frames.barrier.2.2 ⟨fun i lt => listOwn.apart _ (M2.frames.barrier.2.1.2 i lt),
      text M2.frames.barrier.2.1⟩ ⟨M2.frames.apart, away, front72 engine⟩ sp2 ⟨arrIs, size⟩
    M2.keeps.2.2 ⟨(keep 216 (by decide) (by decide)).trans header.1,
      (keep 96 (by decide) (by decide)).trans header.2.1,
      (keep 112 (by decide) (by decide)).trans header.2.2⟩
    ⟨M2.saved.first, M2.saved.stack.1, M2.saved.cap⟩ ?_ (by omega))
    fun ⟨pc3, r3, z⟩ ⟨pc3, link3, sp3, g3, b10, b11, b12, mem3⟩ => ?_
  · rw [word, BitVec.toNat_ofNat]
    omega
  dsimp only at pc3 link3 sp3 g3 b10 b11 b12 mem3
  obtain ⟨mid, one, two⟩ := appended_changes u j.pl.vm arr 4 x.ptr (word x.bytes.length)
    (word x.cap)
  obtain ⟨l1, l2, l4, l3⟩ := appended_reads (more := 4) (data := x.ptr) (len := word x.bytes.length)
    (cap := word x.cap) u engine
  rw [← mem3] at two l1 l2 l3 l4
  have inner : GoOwned j.p j.H (w.a.callee 256 (w.a.depth - 256) 296) w.I (j.pl.vm + 128) 24 u :=
    listOwn.callee M2.frames.frame (by have := M.frames.area.1; omega)
      (by have := M.frames.area.2; omega)
  have total : GoSpent j.H (w.a.sp - word 256)
      (slots (w.a.sp - word 256) :: [(j.pl.vm + 128, 24)]) (j.H.charge 96) m1 z :=
    ((grew.wider (fun p mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .head _) le_rfl).trans (.store inner (.tail _ (.head _)) one)).fill free two
  have grown1 := (GoSpent.store (rs := [(j.pl.vm + 128, 24)]) listOwn (.head _) one).grown
  have grown2 := (GoSpent.store (rs := [(arr, 96)]) (mine.after grown1) (.head _) two).grown
  exact .done ⟨arr, pc3, link3, sp3, g3.trans g2, ⟨b10, b11, b12⟩,
    M.called total (fun p mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact .head _),
    spent_up M.frames.frame (by decide) M.frames.area.1 total, ⟨l1, l2, l4⟩,
    (mine.after grown1).after grown2, fun i lt live => free i lt (M.spent.grown.live _ live),
    aligned, l3⟩

end BtcLean.Impl.ISA.RV64.Loop
