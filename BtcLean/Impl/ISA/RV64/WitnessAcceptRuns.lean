import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.RV64.LeafCommitRun
import BtcLean.Impl.ISA.RV64.WitnessAcceptAsked
import BtcLean.Impl.ISA.RV64.WitnessAcceptEnd
import BtcLean.Impl.ISA.RV64.WitnessStartCopy
import BtcLean.Impl.ISA.RV64.WitnessStartSizes

/-!
  # verifyWitnessProgram for a later version on RV64

  Checked claims:
  * `LaterAsked.runs`: for each program with a version other than zero, except for a Taproot
    spend, the function returns nil. It changes no word outside of its frame and of new
    memory.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Execute (memEqualAny)
open BtcLean.Impl.ISA.RV64.Taproot (hopEqual)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {G : Ground} {lib : Library} {f link prog wit : Word} {d n count room off : Nat}
  {program : List UInt8} {x : Item} {t : State} {r : Nat → Word}

/-- The function has returned nil, and the main stack is the same. -/
def Accepted (G : Ground) (f link : Word) (t : State) : Prop :=
  Leaving G f [] (G.H.charge 24) link t ∧ t.regs 10 = 0

/-- The place `off` of the function before any call. -/
abbrev LaterAt (G : Ground) (f : Word) (d : Nat) (link wit : Word) (count room off : Nat)
    (t : State) : Prop :=
  Site G (fun _ => False) f d [] [] 0 (kept link G.vm wit count room) off t

/-- The end of the function after the check of the main stack. -/
private theorem finishes (H : LaterAsked G lib f d link prog program n x)
    (S : LaterAt G f d link wit count room 1474 t) :
    Served G.p lib (Accepted G f link) t := by
  have code := H.code _ S.phase.same
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P code
  subst pc
  obtain ⟨stored, single, _, _, st⟩ := H.now P
  have low := (P.body (qs := []) nofun).low
  have saved := P.words (392, G.vm) (by simp [kept])
  have home : readLE m f 8 = link := by
    have := P.words (0, link) (.head _)
    rwa [show f + word 0 = f from BitVec.add_zero _] at this
  by_cases many : 2 ≤ n
  · refine .block (nil_later code.self.1 code.self.2.2 stack saved stored many H.small.1.2 home
      H.even low.1 low.2.2) fun u ⟨pc, sp, g, nil, mem⟩ => .done ⟨⟨pc, sp, g.trans thread, ?_⟩, nil⟩
    dsimp only at mem
    rw [mem]
    exact P.spent.weaken (Nat.zero_le _)
  obtain rfl : n = 1 := by have := H.small.1.1; omega
  refine .block (copies code.self.1 code.self.2.2 stack saved stored single.header.2 low.1
    low.2.2) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, from_, sp, g, self, mem⟩
  dsimp only at pc from_ sp g self mem
  subst pc m1
  refine copies_main (rest := [x]) P.stage H.deep P.words code.save code.barrier st.1 st.2.2.1
    ((by decide : 1 ≤ 1003).trans P.stage.wide.1) ?_ from_ sp (g.trans thread) self fun u C => ?_
  · have one : _ ≤ G.H.room G.start := H.rich
    have two : _ ≤ G.H.room m + 0 := P.spent.grown.room
    exact one.trans two
  have low1 := C.body.low
  have linked := code.self.now C.body.stage.frame
  obtain ⟨_, r2, m2⟩ := u
  obtain ⟨pc2, sp2, g2, b, _, len, table, rows⟩ := C
  dsimp only at pc2 sp2 g2 b len table rows low1 linked
  subst pc2
  obtain ⟨byte, bytes, _⟩ := H.item
  have all : ∀ y ∈ [x], y.bytes.length = 1 := by simp [bytes]
  refine .block (measures linked code.self.1 table.1 table.2 (by simp) sp2 ⟨rfl, len⟩ rows.sizes
    ((Loop.lengths_all (P := (· < 2 ^ 63))).mpr fun y mem => by rw [all y mem]; decide)) ?_
  rintro ⟨_, r3, m3⟩ ⟨sp3, g3, mem3, ⟨pc3, _⟩ | ⟨_, long⟩⟩
  swap
  · obtain ⟨i, lt, big⟩ := long
    have := (Loop.lengths_all (P := (· ≤ 520))).mpr (fun y mem => by rw [all y mem]; decide) i lt
    omega
  dsimp only at sp3 g3 mem3 pc3
  subst pc3 m3
  have home1 : readLE m2 f 8 = link := by
    have := b.words (0, link) (.head _)
    rwa [show f + word 0 = f from BitVec.add_zero _] at this
  refine .block ((ending code.self.1).nil linked sp3 home1 H.even low1.1 low1.2.2)
    fun v ⟨pc, sp4, g4, nil, mem⟩ => .done ⟨⟨pc, sp4, g4.trans (g3.trans g2), ?_⟩, nil⟩
  dsimp only at mem
  rw [mem]
  have := P.spent.trans b.spent
  rwa [Nat.zero_add] at this

/-- The function accepts the main stack in the default case. -/
private theorem default (H : LaterAsked G lib f d link prog program n x)
    (S : LaterAt G f d link wit count room 1308 t) (self : t.regs 10 = G.vm) :
    Served G.p lib (Accepted G f link) t := by
  have code := H.code _ S.phase.same
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P self code
  subst pc
  obtain ⟨_, single, flags, _⟩ := H.now P
  refine .block (accepts code.self.1 code.self.2.2 self single (flags ▸ H.flags.2)) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, sp, g, mem⟩
  dsimp only at pc sp g mem
  subst m1
  exact finishes H ⟨pc, sp.trans stack, g.trans thread, P⟩

/-- The function compares a program of two bytes with the pay-to-anchor program. -/
private theorem compares_anchor (H : LaterAsked G lib f d link prog program n x)
    (S : LaterAt G f d link wit count room 1192 t) (one : n = 1) (two : program.length = 2)
    (args : t.regs 10 = G.vm ∧ t.regs 5 = 2 ∧ t.regs 6 = prog) :
    Served G.p lib (Accepted G f link) t := by
  have code := H.code _ S.phase.same
  obtain ⟨_, r, m⟩ := t
  obtain ⟨pc, stack, thread, P⟩ := S
  dsimp only at pc stack thread P code args
  subst pc one
  obtain ⟨stored, _⟩ := H.now P
  rw [two] at stored
  have low := (P.body (qs := []) nofun).low
  refine .block (anchors code.self.1 code.self.2.2 args.1 stored args.2 stack low.2.1 low.2.2) ?_
  rintro ⟨_, r1, m1⟩ ⟨pc, from_, sp, g, a10, a11, a12, mem⟩
  dsimp only at pc from_ sp g a10 a11 a12 mem
  subst pc
  have writes : Changes [(f + word 146, 2)] m m1 := by
    rw [mem]
    exact (Changes.store (off := 0) (.head _) (by decide) (by simp [word]) m 78).trans
      (.store (off := 1) (.head _) (by decide) (by simp [word, BitVec.add_assoc]) _ 115)
  have Q : LaterAt G f d link wit count room 1242 ⟨verify + word 1242, r1, m1⟩ := by
    refine ⟨rfl, sp, g.trans thread, P.local_ (fun x off => writes x fun r mem => ?_)
      fun w mem => ?_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact Inside.outside (q := (f + word 0, 384)) ⟨146, by simp [word], by
        dsimp only; decide⟩ (off _ (.head _))
    · refine (writes.read ?_).trans (P.words w mem)
      have place : (w.1 + 8 ≤ 146 ∨ 148 ≤ w.1) ∧ w.1 + 8 ≤ 432 := by
        revert w
        simp [kept]
      exact .single (Segwit.gap_disjoint (by omega) (by omega) (by omega))
  have code1 := H.code _ Q.phase.same
  have low1 := (Q.phase.body (qs := []) nofun).low
  refine .block (hopEqual code1.equalJump m1 r1 fun _ _ => rfl) ?_
  rintro ⟨_, r2, m2⟩ ⟨pc, regs, mem2⟩
  dsimp only at pc regs mem2
  subst pc m2
  have flag := code1.scalar
  have from2 : r2 1 = verify + word 1242 := (regs 1 (by decide)).trans from_
  refine .block (memEqualAny code1.equal.2.2 code1.equal.1 (n := 2) (by decide)
    (two ▸ H.program) (low1.1.field 146 2 (by decide))
    (by simpa using (flag.1.2 0 (by decide)).1) flag.2 ((regs 10 (by decide)).trans a10)
    ((regs 11 (by decide)).trans a11) ((regs 12 (by decide)).trans a12)
    (by rw [from2]; decide)).arrives ?_
  rintro ⟨_, r3, m3⟩ ⟨pc, sp3, g3, mem3, bit, _⟩
  dsimp only at pc sp3 g3 mem3 bit
  rw [from2] at pc
  subst pc m3
  have sp3 : r3 2 = f := sp3.trans ((regs 2 (by decide)).trans sp)
  have g3 : r3 27 = G.g := g3.trans ((regs 27 (by decide)).trans (g.trans thread))
  obtain ⟨stored1, single, _⟩ := H.now Q.phase
  rw [two] at stored1
  refine .block (anchored code1.self.1 code1.self.2.2 stored1 sp3 low1.1 low1.2.2
    (Q.phase.words (392, G.vm) (by simp [kept])) bit) ?_
  rintro ⟨_, r4, m4⟩ ⟨way, sp4, g4, self4, mem4⟩
  dsimp only at way sp4 g4 self4 mem4
  subst m4
  rcases way with rfl | rfl
  · exact default H ⟨rfl, sp4, g4.trans g3, Q.phase⟩ self4
  refine .block (accepts_anchor code1.self.1 code1.self.2.2 self4 single) ?_
  rintro ⟨_, r5, m5⟩ ⟨pc, sp5, g5, mem5⟩
  dsimp only at pc sp5 g5 mem5
  subst pc m5
  exact finishes H ⟨rfl, sp5.trans sp4, g5.trans (g4.trans g3), Q.phase⟩

/-- verifyWitnessProgram for a program with a later version. -/
theorem LaterAsked.runs (H : LaterAsked G lib f d link prog program n x)
    (ret : r 1 = link) (stack : r 2 = f + word 384) (thread : r 27 = G.g)
    (args : r 10 = G.vm ∧ r 11 = wit ∧ r 12 = word count ∧ r 13 = word room) :
    Served G.p lib (Accepted G f link) ⟨verify, r, G.start⟩ := by
  have code0 := (H.code G.start fun _ _ => rfl).self
  have code : Linked G.p G.I G.start (verify, btcdRV64VerifyWitnessProgram) :=
    ⟨code0.1, code0.2.1.mono fun _ s => s.resolve_right id, code0.2.2⟩
  refine .block (enters (own := []) (rs := []) H.stage le_rfl code ret stack thread args
    nofun ⟨.nil, nofun⟩) fun t ⟨S, a10, _, _⟩ => ?_
  replace S : LaterAt G f d link wit count room 52 t := S
  have code := (H.code _ S.phase.same).self
  obtain ⟨_, r1, m⟩ := t
  obtain ⟨pc, sp, g, P⟩ := S
  dsimp only at pc sp g P a10 code
  subst pc
  obtain ⟨stored, single, flags, mark, st⟩ := H.now P
  refine .block (leaves code.1 code.2.2 a10 stored H.small.1.1 H.small.1.2) ?_
  rintro ⟨_, r2, m2⟩ ⟨pc, sp2, g2, self2, five2, six2, mem⟩
  dsimp only at pc sp2 g2 self2 five2 six2 mem
  subst pc m2
  by_cases taproot : n = 1 ∧ program.length = 32 ∧ readLE m (G.vm + 82) 1 = 0
  · obtain ⟨rfl, size, zero⟩ := taproot
    rw [size] at stored five2
    refine .block (unready code.1 code.2.2 self2 stored ⟨five2, six2⟩ zero
      (flags ▸ H.quiet rfl size (mark ▸ zero))) ?_
    rintro ⟨_, r3, m3⟩ ⟨pc, sp3, g3, mem⟩
    dsimp only at pc sp3 g3 mem
    subst pc m3
    have low := (P.body (qs := []) nofun).low
    have home : readLE m f 8 = link := by
      have := P.words (0, link) (.head _)
      rwa [show f + word 0 = f from BitVec.add_zero _] at this
    refine .block (nil_unready code.1 code.2.2 (sp3.trans (sp2.trans sp)) home H.even low.1 low.2.2)
      fun u ⟨pc, sp4, g4, nil, mem⟩ =>
        .done ⟨⟨pc, sp4, g4.trans (g3.trans (g2.trans g)), ?_⟩, nil⟩
    dsimp only at mem
    rw [mem]
    exact P.spent.weaken (Nat.zero_le _)
  refine .block (later code.1 code.2.2 self2 stored ⟨H.small.1.2, H.small.2⟩ ⟨five2, six2⟩
    taproot) ?_
  rintro ⟨_, r3, m3⟩ ⟨pc, sp3, g3, self3, five3, six3, mem⟩
  dsimp only at pc sp3 g3 self3 five3 six3 mem
  subst pc m3
  have S3 : LaterAt G f d link wit count room 1192 ⟨verify + word 1192, r3, m⟩ :=
    ⟨rfl, sp3.trans (sp2.trans sp), g3.trans (g2.trans g), P⟩
  by_cases anchor : n = 1 ∧ program.length = 2
  · exact compares_anchor H S3 anchor.1 anchor.2 ⟨self3, five3.trans (by rw [anchor.2]; rfl), six3⟩
  refine .block (plain code.1 code.2.2 self3 stored ⟨H.small.1.2, H.small.2⟩ five3 anchor) ?_
  rintro ⟨_, r4, m4⟩ ⟨pc, sp4, g4, self4, mem⟩
  dsimp only at pc sp4 g4 self4 mem
  subst pc m4
  exact default H ⟨rfl, sp4.trans S3.stack, g4.trans S3.thread, P⟩ self4

end BtcLean.Impl.ISA.RV64.WitnessStart
