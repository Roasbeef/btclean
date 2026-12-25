import BtcLean.Impl.ISA.RV64.SavedStackGet
import BtcLean.Impl.ISA.RV64.WitnessStartRestacked
import BtcLean.Impl.ISA.RV64.WitnessStartSizes

/-!
  # verifyWitnessProgram asks for the main stack on RV64

  Checked claims:
  * `Restacked.gets`: getStack makes a copy of the main stack, and the frame keeps its
    words.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Rows)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {A : Ask} {lib : Library} {q : ListSite} {J I : Word → Prop} {script : List UInt8}
  {arr text g : Word} {e depth fee turn copy cost capacity size n : Nat} {rest front : List Item}
  {t : State} {p : Permissions} {H : GoHeap} {a : StackArea} {start m heap : Memory}
  {post : State → Prop}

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
  G.I x ∨ Hits (G.vm + 296, 8) x ∨ Hits (G.main, 24 * 1003) x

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

/-- The function calls getStack, which returns a copy of the headers. -/
theorem Restacked.gets (R : Restacked A J cost script arr capacity text size rest q.done t)
    (H : Asked A lib e depth fee turn copy) (which : q = keySite ∨ q = hashSite)
    (few : rest.length ≤ 1000) (rich : copy ≤ A.G.H.room t.mem)
    (next : ∀ u, Restacked A J (cost + copy) script arr capacity text size rest 1580 u →
      u.regs 11 = word rest.length → Span A.G.p.readable (u.regs 10) (24 * rest.length) →
      (u.regs 10).toNat % 8 = 0 → Rows u.mem (u.regs 10) rest → Served A.G.p lib post u) :
    Served A.G.p lib post t := by
  have code := R.site.code H.code
  obtain ⟨_, r, m⟩ := t
  obtain ⟨⟨pc, stack, thread, P⟩, fresh, L, count, rows⟩ := R
  dsimp only at pc stack thread P L count rows code rich
  subst pc
  have S := P.stage
  have b := P.body (qs := []) nofun
  have pay := H.copies _ few
  have K := (H.now P fun _ h => h).1
  refine .block (asksItems which code.self.2.2 code.self.1 b.low.1 b.low.2.2 K.1 K.2.1
    stack (P.words (392, A.G.vm) (by simp [Ask.words, WitnessStart.kept])) K.2.2.1 K.2.2.2.1
    K.2.2.2.2.2) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, link, sp, g, a10, mem⟩
  dsimp only at pc link sp g a10 mem
  subst pc m1
  have sf := stock_frame S (by dsimp only; decide)
  have link' {t : Word × Array (BitVec 8)} (l : Linked A.G.p (fun x => A.G.I x ∨ J x) m t) :
      Linked A.G.p (Stock (A.G.later J m)) m t := ⟨l.1, l.2.1.mono fun _ => .inl, l.2.2⟩
  have barrier := code.redeem.refill.barrier
  have mainIs : readLE m (A.G.vm + 288) 8 = A.G.main :=
    (S.frame.read S.fixed.1).trans S.header.1
  have part : 24 * rest.length ≤ 24 * 1003 := by omega
  have table : Span A.G.p.readable A.G.main (24 * rest.length) := SavedStack.front S.rows.read part
  refine SavedStack.getStack_run (post := post) (data := A.G.main) (n := rest.length)
    code.save.alloc sf (by have := H.deep.1; dsimp only; omega) (by dsimp only; decide)
    (link' code.save.get) (link' code.save.jump) (link' code.save.body)
    ⟨code.save.desc.1, code.save.desc.2.1.mono fun _ => .inl, code.save.desc.2.2⟩
    ⟨barrier.2.1.mono fun _ => .inl, barrier.1, barrier.2.2⟩
    ⟨stock_record S, S.read.field 288 24 (by decide), ?_⟩ ⟨mainIs, ?_⟩ (by omega)
    ⟨⟨table.1, fun i lt => .inr (.inr (hits_offset (by omega)))⟩, table, S.lined.2⟩ sp
    (g.trans thread) a10 (by rw [link]; decide) (pay.trans rich) fun u got => ?_
  · have := S.lined.1
    change A.G.vm.toNat % 8 = 0 at this
    change (A.G.vm + 288).toNat % 8 = 0
    rw [BitVec.toNat_add, show (288 : Word).toNat = 288 from rfl]
    omega
  · rw [BitVec.add_assoc]
    exact count
  have new := got.copy
  have s := top_spent (a := ⟨A.f, A.d, 432⟩) S.frame new.step
  have c := ((P.forget (l' := A.words.tail) fun _ => List.mem_of_mem_tail).body (qs := [])
    nofun).step (o := 0) (n := 16) s rfl (by decide) (by decide)
  rw [Nat.zero_add] at c
  have words : FrameWords u.mem A.f A.words := fun w mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · have old := P.words (0, A.link) (.head _)
      dsimp only at old ⊢
      rw [show A.f + word 0 = A.f from BitVec.add_zero _] at old ⊢
      exact new.link.trans old
    · exact c.words w mem
  have c' : Body (A.G.later J m) A.f A.d 384 32 [] m (A.G.H.charge (24 * rest.length)) A.words
      u.mem := { c with words := words }
  have Q := P.close (K := fun _ => False) (mine := []) c' (by decide) nofun
    nofun nofun nofun .nil nofun
  have keep := Phase.kept (K := fun _ => False) c'
  simp only [or_false, List.append_nil] at Q keep
  have fixed {b : Word} {k : Nat} (own : GoOwned A.G.p A.G.H ⟨A.f, A.d, 432⟩
      (A.G.later J m).I b k m) : ∀ o l, o + l ≤ k → readLE u.mem (b + word o) l =
        readLE m (b + word o) l := fun o l inner =>
    s.read (own.safe.field o l inner) (.single
      ((own.frame S.frame (off := 0) (l := 16) (by dsimp only; decide)).field o l inner))
  refine next u ⟨⟨got.pc.trans link, got.stack, got.thread, Q.raise ?_⟩, fresh, L.kept keep, ?_, ?_⟩
    got.size.1 new.read.1 new.read.2 (rows.copied new.copied)
  · exact Nat.add_le_add_left pay _
  · have := fixed S.depth 0 8 (by decide)
    rw [show (A.G.later J m).vm + 296 + word 0 = A.G.vm + 296 from BitVec.add_zero _] at this
    exact this.trans count
  · exact rows.kept fun o l inner => fixed S.rows o l (by omega)

end BtcLean.Impl.ISA.RV64.WitnessStart
