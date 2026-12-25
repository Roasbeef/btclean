import BtcLean.Impl.ISA.RV64.ScriptHashEnd
import BtcLean.Impl.ISA.RV64.ScriptHashEntered
import BtcLean.Impl.ISA.RV64.ScriptHashInstall
import BtcLean.Impl.ISA.RV64.ScriptHashJudge
import BtcLean.Impl.ISA.RV64.ScriptHashList
import BtcLean.Impl.ISA.RV64.ScriptHashTurn

/-!
  # From the locking script of a P2SH output to the redeem script on RV64

  Checked claims:
  * After a true locking script, every run parses the redeem script, restores
    the saved stack and gets to the first opcode of the redeem script.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {old g vm pair main ra data cap ldata lcap buf q : Word} {bytes locking : List UInt8}
  {t : State} {depth d n ordinal count : Nat}

/-- A stack header with unchanged words. -/
private theorem kept_header {a b : Memory} {x y z : Word}
    (h0 : readLE b (vm + word 288) 8 = readLE a (vm + word 288) 8)
    (h1 : readLE b (vm + word 296) 8 = readLE a (vm + word 296) 8)
    (h2 : readLE b (vm + word 304) 8 = readLE a (vm + word 304) 8)
    (h : SliceAt a (vm + 288) x y z) : SliceAt b (vm + 288) x y z := by
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
  exact ⟨h0.trans h.1, h1.trans h.2.1, h2.trans h.2.2⟩

/-- From the end of a true locking script, every run gets to the redeem
script. -/
theorem enterRun (grow : GrowsList p lib H) (boxes : Boxes p lib H)
    (w : World p H I t.mem old g vm pair main depth) (tools : Tools p I t.mem)
    (script : ParseInput p I t.mem old g ldata lcap locking) (short : locking.length ≤ 10000)
    (after : PushAfter (Wide H I old) t.mem old vm main ra g ldata 1 locking
      locking.length lcap.toNat (d + 1) ordinal count t)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440) (bound : d + 1 ≤ 1000)
    (some_ : 0 < d)     (tokenizer : readLE t.mem (base old + 248) 8 = vm + 176)
    (marked : readLE t.mem (vm + 82) 1 = 1) (version : readLE t.mem (vm + 80) 2 = 0)
    (list : readLE t.mem (vm + 128) 8 = pair ∧ readLE t.mem (vm + 144) 8 = 2)
    (array : Span I pair 48 ∧ Span p.readable pair 48)
    (item : SliceAt t.mem (StackPush.slot main d) buf 1 1)
    (own : GoOwned p H ⟨base old, depth, 392⟩ I buf 1 t.mem) (one : t.mem buf = 1)
    (miss : DisjointRead buf 1 vm 440 ∧ DisjointRead buf 1 main (24 * 1003))
    (slice : readLE t.mem (vm + 264) 8 = q ∧ readLE t.mem (vm + 272) 8 = word (n + 1) ∧
      readLE t.mem (vm + 280) 8 = word (n + 1)) (few : n ≤ 1000)
    (source : Span I q (24 * (n + 1)) ∧ Span p.readable q (24 * (n + 1)) ∧ q.toNat % 8 = 0)
    (header : SliceAt t.mem (q + word (24 * n)) data (word bytes.length) cap)
    (redeem : ParseInput p I t.mem old g data cap bytes) (small : bytes.length ≤ 10000)
    (nonempty : bytes ≠ []) (tables : Tables p I data bytes t.mem)
    (room : H.charge 24 + H.charge 96 ≤ H.room t.mem)
    (next : ∀ u arr heap, Entered p H I t.mem heap old g vm arr main ra data cap q bytes depth n u →
      Served p lib post u) :
    Served p lib post t := by
  have w0 := w.fix own miss script
  have wide : ∀ x, I x → I x ∨ Inner buf 1 x := fun _ => .inl
  have script0 := script.rebase (J := fun x => I x ∨ Inner buf 1 x) (heap := t.mem)
    (fun _ _ => rfl) wide
  refine endRun boxes w0 (tools.after w.frame wide) script0 short (by omega) apart after.rebase
    (by omega) fun e ended => ?_
  obtain ⟨at_, top, thread, world, frame, grown, engine, items, slots⟩ := ended
  obtain ⟨pc, r, m1⟩ := e
  dsimp only at at_ top thread world frame grown engine items slots
  subst pc
  have tools1 := tools.after w.frame wide |>.after frame fun _ => id
  have input (x : Word) (mem : I x) : m1 x = t.mem x := frame.same x (.inl mem)
  have read {b : Word} {k : Nat} (span : Span I b k) : readLE m1 b k = readLE t.mem b k :=
    frame.read (span.mono wide)
  obtain ⟨f152, f136, f424, f360, f312, f328⟩ := after.fields
  obtain ⟨c0, c256, c264, c280, c288⟩ := after.calls
  have field (off k : Nat) (fits : off + k ≤ 440) (gap : off + k ≤ 160 ∨ 168 ≤ off) :=
    engine off k fits gap
  have stack := after.header
  refine turnRun (a := ⟨base old, depth, 392⟩) (item := [1]) (n := n) (d := d) (pair := pair)
    (q := q) (data := data) (cap := cap) (bytes := bytes) (buf := buf) (icap := 1) grow
    world.frame world.engine aligned.1 world.items aligned.2 apart
    (show 328 ≤ depth by have := w.deep; omega) (show 296 ≤ 392 by decide) tools1.step tools1.check
    tools1.pop tools1.nip tools1.parser tools1.token tools1.growJump tools1.grow tools1.set
    tools1.drop tools1.desc ?_ tools1.barrier top thread ((slots 264 (by decide)).trans c264)
    ((field 152 8 (by decide) (by decide)).trans f152)
    ((field 82 1 (by decide) (by decide)).trans marked)
    ((field 80 2 (by decide) (by decide)).trans version)
    ((field 424 8 (by decide) (by decide)).trans f424)
    ⟨(field 128 8 (by decide) (by decide)).trans list.1,
      (field 136 8 (by decide) (by decide)).trans f136,
      (field 144 8 (by decide) (by decide)).trans list.2⟩
    ⟨array.1.mono wide, array.2⟩ some_ bound ?_ ?_ ?_ ?_ (by decide) (by decide)
    ⟨(field 264 8 (by decide) (by decide)).trans slice.1,
      (field 272 8 (by decide) (by decide)).trans slice.2.1,
      (field 280 8 (by decide) (by decide)).trans slice.2.2⟩ few
    ⟨source.1.mono wide, source.2⟩ ?_ (redeem.backing.mono wide)
    (fun i hi => (input _ (redeem.backing.2 i hi)).trans (redeem.contents i hi)) (by omega)
    redeem.fits redeem.limit nonempty redeem.valid ?_ fun t2 v arr parsed loading restored => ?_
  · exact (tables.after input |>.mono wide)
  · exact kept_header (field 288 8 (by decide) (by decide)) (field 296 8 (by decide) (by decide))
      (field 304 8 (by decide) (by decide)) stack
  · have row (o : Nat) (fits : o + 8 ≤ 24) :
        readLE m1 (StackPush.slot main d + word o) 8 =
          readLE t.mem (StackPush.slot main d + word o) 8 := by
      have h := items (24 * d + o) 8 (by omega)
      rwa [show main + word (24 * d + o) = StackPush.slot main d + word o by
        rw [StackPush.slot, word, word, word, BitVec.ofNat_add, BitVec.add_assoc]] at h
    exact ⟨(row 0 (by decide)).trans item.1, (row 8 (by decide)).trans item.2.1,
      (row 16 (by decide)).trans item.2.2⟩
  · exact ⟨by simpa [word] using inner (I := I) (off := 0) (size := 1) own.read.1 le_rfl, own.read⟩
  · intro j hj
    obtain rfl : j = 0 := by simpa using hj
    rw [show buf + word 0 = buf from BitVec.add_zero _]
    exact (frame.same buf (.inr (by
      rw [Inner, BitVec.sub_self]
      decide))).trans one
  · have row := source.1.field (24 * n) 24 (by omega)
    exact ⟨(read (row.field 0 8 (by decide))).trans header.1,
      (read (row.field 8 8 (by decide))).trans header.2.1,
      (read (row.field 16 8 (by decide))).trans header.2.2⟩
  · have := grown.room
    omega
  -- The later memory.
  have grown2 := grown.trans (parsed.grown.trans restored.grown)
  rw [Nat.zero_add] at grown2
  have same (x : Word) (mem : I x) : t2.mem x = t.mem x :=
    (restored.frame.same x (.inl mem)).trans ((parsed.frame.same x (.inl mem)).trans (input x mem))
  have frame2 := w.frame.lifted grown2 same
  have own2 : GoOwned p H ⟨base old, depth, 392⟩ I arr 96 t2.mem :=
    { restored.list.1 with apart := fun x mem => restored.list.1.apart x (.inl mem) }
  have w2 := (w.after frame2 grown2 script).list own2 (by decide) restored.list.2.2.2
  have script2 := redeem.rebase (J := fun x => I x ∨ Inner arr 96 x) same fun _ => .inl
  have w3 := w2.fix own2 restored.list.2.2 (redeem.rebase same fun _ => id)
  have slot (off : Nat) (h : off = 0 ∨ 224 ≤ off) (fits : off + 8 ≤ 296) :
      readLE t2.mem (base old + word off) 8 = readLE t.mem (base old + word off) 8 := by
    refine (restored.slots off (by omega) fits).trans (Eq.trans ?_ (slots off (by omega)))
    rcases h with rfl | h
    · rw [show base old + word 0 = base old from BitVec.add_zero _]
      exact parsed.link
    · exact parsed.slots off h fits
  have fields2 (off k : Nat) (fits : off + k ≤ 440) (g1 : off + k ≤ 128 ∨ 176 ≤ off)
      (g2 : off + k ≤ 296 ∨ 304 ≤ off) (g3 : off + k ≤ 376 ∨ 384 ≤ off) :
      readLE t2.mem (vm + word off) k = readLE t.mem (vm + word off) k :=
    (restored.other off k fits (by omega) (by omega) g2).trans
      ((parsed.other off k fits (by omega) g2 g3).trans (field off k fits (by omega)))
  obtain ⟨pc, r2, m2⟩ := t2
  refine Served.block (installRun (index := 2) (d := n) (ra := ra) (w3.wide script2)
    (script2.rebase (fun _ _ => rfl) fun _ mem => Wide.input mem) loading rfl
    ((slot 248 (by omega) (by decide)).trans tokenizer)
    ⟨(slot 0 (by omega) (by decide)).trans c0, (slot 256 (by omega) (by decide)).trans c256,
      (slot 264 (by omega) (by decide)).trans c264, (slot 280 (by omega) (by decide)).trans c280,
      (slot 288 (by omega) (by decide)).trans c288⟩ ?_ ?_ ?_ ?_ (by omega)) ?_
  · exact ⟨(restored.other 152 8 (by decide) (by decide) (by decide) (by decide)).trans
        parsed.index,
      restored.fields.2.1, (fields2 424 8 (by decide) (by decide) (by decide) (by decide)).trans
      f424,
      (fields2 360 8 (by decide) (by decide) (by decide) (by decide)).trans f360,
      (fields2 312 1 (by decide) (by decide) (by decide) (by decide)).trans f312,
      (fields2 328 8 (by decide) (by decide) (by decide) (by decide)).trans f328⟩
  · have h0 := fields2 288 8 (by decide) (by decide) (by decide) (by decide)
    have h2 := fields2 304 8 (by decide) (by decide) (by decide) (by decide)
    simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at stack ⊢
    exact ⟨h0.trans stack.1, restored.size, h2.trans stack.2.2⟩
  · exact (restored.other 160 8 (by decide) (by decide) (by decide) (by decide)).trans
      parsed.counters.1
  · exact (restored.other 376 8 (by decide) (by decide) (by decide) (by decide)).trans
      parsed.counters.2
  rintro u ⟨ready, -, prior, sep, -, -, kept⟩
  refine next u arr m2 ⟨w3, ready, frame2, grown2,
    ⟨(kept 128 8 (by decide) (by decide)).trans restored.fields.1,
      (kept 136 8 (by decide) (by decide)).trans restored.fields.2.1,
      sep.trans restored.fields.2.2.2⟩,
    ⟨restored.list.1.read, restored.list.2.1, by
      have h := restored.redeem
      simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact h⟩, fun j hj x mem => ?_, fun off k fits a b c => ?_⟩
  · refine (Eq.trans ?_ (restored.items j hj x mem)).trans ?_
    · refine prior j hj x ?_
      fin_cases mem <;> decide
    have span : Span I (q + word (24 * j) + x) 8 := by
      have row := source.1.field (24 * j) 24 (by omega)
      have le : x.toNat + 8 ≤ 24 := by fin_cases mem <;> decide
      simpa using row.field x.toNat 8 le
    exact (parsed.frame.read (span.mono wide)).trans (read span)
  · exact (kept off k fits (by omega)).trans (fields2 off k fits (by omega) b c)

end BtcLean.Impl.ISA.RV64.ScriptHash
