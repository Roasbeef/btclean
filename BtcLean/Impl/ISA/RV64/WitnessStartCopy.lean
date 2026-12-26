import BtcLean.Impl.ISA.HandlerPhase
import BtcLean.Impl.ISA.RV64.LoopSave
import BtcLean.Impl.ISA.RV64.SavedStackGet
import BtcLean.Impl.ISA.RV64.WitnessStartSite

/-!
  # The copy of the main stack in verifyWitnessProgram on RV64

  Checked claims:
  * `copies_main`: getStack makes a copy of the main stack. The frame of
    verifyWitnessProgram keeps its words.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Rows)
open BtcLean.Impl.ISA.RV64.Loop (SaveCode)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {lib : Library} {J I : Word → Prop} {g f link vm wit : Word} {d n cost k room : Nat}
  {rest : List Item} {p : Permissions} {H : GoHeap} {a : StackArea} {start m heap first : Memory}
  {r : Nat → Word} {G : Ground} {rs own : List (Word × Nat)} {post : State → Prop}

/-- A callee at the same stack pointer changes at most the first bytes of the
frame. -/
theorem top_spent (f : GoFrame p H a g I start m)
    (s : StackArea.Step H ⟨a.sp, a.depth, n⟩ cost m heap) :
    GoSpent H a.sp [(a.sp + word 0, n)] cost m heap := by
  refine ⟨s.grown, fun x safe off => s.kept x safe ?_⟩
  have low := f.held.deep
  have base : (a.sp - word a.depth).toNat = a.sp.toNat - a.depth := StackArea.below_nat (by omega)
  have far := off _ (.head _)
  have high := safe.high
  have := x.isLt
  have := a.sp.isLt
  dsimp only at far
  rw [show a.sp + word 0 = a.sp from BitVec.add_zero _, BitVec.toNat_sub] at far
  unfold StackArea.Off
  dsimp only
  rw [BitVec.toNat_sub, base]
  omega

/-- The record of the main stack and its rows as inputs of getStack. -/
private def Stock (G : Ground) (x : Word) : Prop :=
  G.I x ∨ Hits (G.vm + 296, 8) x ∨ Hits (G.main, 24 * G.rows) x

/-- The frame of getStack. -/
private theorem stock_frame {G : Ground} (S : Stage G a m) (fits : 16 ≤ a.top) :
    GoFrame G.p G.H ⟨a.sp, a.depth, 16⟩ G.g (Stock G) m m := by
  have fr := S.frame
  refine (fr.enter (d := a.depth) (top := 16) le_rfl fits).rebase.protect (fun x mem => ?_)
    fun x mem => ?_
  · rcases mem with hit | hit
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      exact (S.depth.enter fr le_rfl fits).off.2 i lt
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      exact (S.rows.enter fr le_rfl fits).off.2 i lt
  · rcases mem with hit | hit
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      exact S.depth.safe.2 i lt
    · obtain ⟨i, lt, rfl⟩ := hit.offset
      exact S.rows.safe.2 i lt

/-- The record of the main stack is an input of getStack. -/
private theorem stock_record {G : Ground} (S : Stage G a m) :
    Span (Stock G) (G.vm + 288) 24 := by
  refine ⟨(S.read.field 288 24 (by decide)).1, fun i lt => ?_⟩
  by_cases one : i < 8
  · exact .inl (S.fixed.1.2 i one)
  by_cases two : i < 16
  · refine .inr (.inl ?_)
    have := hits_offset (a := G.vm + 296) (n := 8) (i := i - 8) (by omega)
    rwa [show G.vm + 296 + word (i - 8) = G.vm + 288 + BitVec.ofNat 64 i by
      rw [show (296 : Word) = 288 + word 8 from rfl, ← BitVec.add_assoc,
        BitVec.add_assoc _ (word 8), word, word, ← BitVec.ofNat_add]
      congr 2
      omega] at this
  · have := S.fixed.2.2 (i - 16) (by omega)
    refine .inl ?_
    rwa [show G.vm + 304 + BitVec.ofNat 64 (i - 16) = G.vm + 288 + BitVec.ofNat 64 i by
      rw [show (304 : Word) = 288 + word 16 from rfl, ← BitVec.add_assoc,
        BitVec.add_assoc _ (word 16), word, ← BitVec.ofNat_add]
      congr 2
      omega] at this

/-- What getStack leaves for the caller. The copy is at the address in register 10. -/
structure Copied (G : Ground) (J : Word → Prop) (f : Word) (d : Nat) (l : List (Nat × Word))
    (rest : List Item) (m : Memory) (u : State) : Prop where
  /-- The caller goes on. -/
  pc : u.pc = verify + 1580
  /-- The stack pointer. -/
  stack : u.regs 2 = f
  /-- The goroutine. -/
  thread : u.regs 27 = G.g
  /-- The memory. -/
  body : Body (G.later J m) f d 384 32 [] m (G.H.charge (24 * rest.length)) l u.mem
  /-- The main stack has not changed. -/
  main : ∀ (b : Word) k, GoOwned G.p G.H ⟨f, d, 432⟩ (G.later J m).I b k m →
    ∀ o l, o + l ≤ k → readLE u.mem (b + word o) l = readLE m (b + word o) l
  /-- The length of the copy. -/
  size : u.regs 11 = word rest.length
  /-- The copy. -/
  table : Span G.p.readable (u.regs 10) (24 * rest.length) ∧ (u.regs 10).toNat % 8 = 0
  /-- Its rows. -/
  rows : Rows u.mem (u.regs 10) rest

/-- getStack makes a copy of the headers on the main stack. -/
theorem copies_main (S : Stage (G.later J m) ⟨f, d, 432⟩ m) (deep : 40 ≤ d)
    (words : FrameWords m f (kept link vm wit n room)) (save : SaveCode G.p lib G.H
      (G.later J m).I m)
    (barrier : Span (G.later J m).I btcdRV64Barrier 4 ∧ DataAccess G.p.readable btcdRV64Barrier 4 ∧
      readLE m btcdRV64Barrier 4 = 0)
    (count : readLE m (G.vm + 296) 8 = word rest.length) (rows : Rows m G.main rest)
    (few : rest.length ≤ G.rows) (rich : G.H.charge (24 * rest.length) ≤ G.H.room m)
    (from_ : r 1 = verify + 1580) (stack : r 2 = f) (thread : r 27 = G.g)
    (self : r 10 = G.vm + 288)
    (next : ∀ u, Copied G J f d (kept link vm wit n room) rest m u → Served G.p lib post u) :
    Served G.p lib post ⟨btcdRV64GetStackBase, r, m⟩ := by
  have sf := stock_frame S (by dsimp only; decide)
  have link' {t : Word × Array (BitVec 8)} (l : Linked G.p (G.later J m).I m t) :
      Linked G.p (Stock (G.later J m)) m t := ⟨l.1, l.2.1.mono fun _ => .inl, l.2.2⟩
  have mainIs : readLE m (G.vm + 288) 8 = G.main := (S.frame.read S.fixed.1).trans S.header.1
  have wide : 1003 ≤ G.rows ∧ G.rows < 2 ^ 31 := S.wide
  have part : 24 * rest.length ≤ 24 * G.rows := by omega
  have table : Span G.p.readable G.main (24 * rest.length) := SavedStack.front S.rows.read part
  refine SavedStack.getStack_run (post := post) (data := G.main) (n := rest.length)
    save.alloc sf deep (by dsimp only; decide) (link' save.get) (link' save.jump) (link' save.body)
    ⟨save.desc.1, save.desc.2.1.mono fun _ => .inl, save.desc.2.2⟩
    ⟨barrier.1.mono fun _ => .inl, barrier.2⟩
    ⟨stock_record S, S.read.field 288 24 (by decide), ?_⟩ ⟨mainIs, ?_⟩ (by omega)
    ⟨⟨table.1, fun i lt => .inr (.inr (hits_offset
      (show i < 24 * G.rows by omega)))⟩, table, S.lined.2⟩ stack
    thread self (by rw [from_]; decide) rich fun u got => ?_
  · have := S.lined.1
    change G.vm.toNat % 8 = 0 at this
    change (G.vm + 288).toNat % 8 = 0
    rw [BitVec.toNat_add, show (288 : Word).toNat = 288 from rfl]
    omega
  · rw [BitVec.add_assoc]
    exact count
  have new := got.copy
  have s := top_spent (a := ⟨f, d, 432⟩) S.frame new.step
  have b : Body (G.later J m) f d 384 32 [] m 0 (kept link vm wit n room).tail m :=
    ⟨S, fun w mem => words w (List.mem_of_mem_tail mem), .refl, nofun⟩
  have c := b.step (o := 0) (n := 16) s rfl (by decide) (by decide)
  rw [Nat.zero_add] at c
  have words' : FrameWords u.mem f (kept link vm wit n room) := fun w mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · have old := words (0, link) (.head _)
      dsimp only at old ⊢
      rw [show f + word 0 = f from BitVec.add_zero _] at old ⊢
      exact new.link.trans old
    · exact c.words w mem
  exact next u {
    pc := got.pc.trans from_
    stack := got.stack
    thread := got.thread
    body := { c with words := words' }
    main := fun b k own o l inner => s.read (own.safe.field o l inner) (.single
      ((own.frame S.frame (off := 0) (l := 16) (by dsimp only; decide)).field o l inner))
    size := got.size.1
    table := new.read
    rows := rows.copied new.copied }

end BtcLean.Impl.ISA.RV64.WitnessStart
