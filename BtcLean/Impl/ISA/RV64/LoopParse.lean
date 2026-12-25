import BtcLean.Impl.ISA.RV64.LoopJudge
import BtcLean.Impl.ISA.RV64.LoopRedeemCode
import BtcLean.Impl.ISA.RV64.ScriptHashRedeem

/-!
  # Step parses the redeem script on RV64

  The redeem script is the top item of the saved stack. Step passes it to
  checkScriptParses and keeps its header in the frame.

  Checked claims:
  * If the redeem script does not parse, then the loop returns an error.
  * Otherwise Step goes on. The header is in the frame, and the engine is
    unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.SavedStack (front)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {r : Nat → Word}
  {link back q : Word} {x : Item} {rest : List Item} {S : Scripts} {cost : Nat}

/-- Step holds the header of a script that parses. -/
structure Checked (j : Job) (w : Turn) (back link q : Word) (x : Item) (rest : List Item)
    (cost : Nat) (m heap : Memory) (t : State) : Prop where
  /-- The place in Step. -/
  pc : t.pc = btcdRV64EngineStepBase + 480
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp - word 256
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- The error is nil. -/
  nil : t.regs 10 = 0
  /-- What Step needs later. -/
  middle : Middle j w back link q (x :: rest) (cost + j.fee) m t.mem
  /-- Only the frame of Step and the heap change. -/
  spent : GoSpent j.H w.a.sp [] j.fee heap t.mem
  /-- The header. -/
  header : readLE t.mem (w.a.sp - word 256 + 216) 8 = x.ptr ∧
    readLE t.mem (w.a.sp - word 256 + 96) 8 = word x.bytes.length ∧
    readLE t.mem (w.a.sp - word 256 + 112) 8 = word x.cap

/-- Step passes the redeem script to checkScriptParses. -/
theorem Middle.parse_asks (M : Middle j w back link q (x :: rest) cost m heap)
    (version : readLE heap (j.pl.vm + 80) 2 = 0) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (nil : r 10 = 0) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + 422, r, heap⟩ fun t =>
      t.pc = btcdRV64CheckScriptParsesBase ∧ t.regs 1 = btcdRV64EngineStepBase + 480 ∧
      t.regs 2 = w.a.sp - word 256 ∧ t.regs 27 = w.g ∧ t.regs 10 = 0 ∧ t.regs 11 = x.ptr ∧
      t.regs 12 = word x.bytes.length ∧ t.regs 13 = word x.cap ∧
      Middle j w back link q (x :: rest) cost m t.mem ∧ GoSpent j.H w.a.sp [] 0 heap t.mem ∧
      t.mem = ScriptHash.redeeming heap (w.a.sp - word 256) x.ptr (word x.bytes.length)
        (word x.cap) := by
  have low := M.frames.lower
  obtain ⟨read, write, lined⟩ := M.frames.spans
  have few := M.saved.stack.2.1
  rw [List.length_cons] at few
  have rows : Span w.I q (24 * (rest.length + 1)) := M.saved.rows.mono fun _ s => s.2
  refine Stepping.arrives (ScriptHash.parseCall (n := rest.length) (q := q) M.frames.step.2.2
    M.frames.step.1 (low.text (k := 296) M.frames.step.2.1 le_rfl) read write lined
    M.frames.engine.1 M.frames.engine.2.2 stack nil M.keeps.2.2
    ⟨M.saved.first, M.saved.stack.1⟩ (by omega) M.saved.stack.2.2.1.1
    (M.saved.rows.mono fun _ s => s.1) M.saved.lined (low.text (k := 296) rows le_rfl)
    M.frames.apart.flip version)
    fun ⟨pc1, r1, m1⟩ ⟨pc1, link1, sp1, g1, nil1, arg1, len1, cap1, mem1⟩ => ⟨_, .refl, ?_⟩
  dsimp only at pc1 link1 sp1 g1 nil1 arg1 len1 cap1 mem1
  have up (o : Nat) : w.a.sp - word 256 + word (256 + o) = w.a.sp + word o := by
    rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have writes : Changes [(w.a.sp - word 256 + word 96, 128)] heap m1 := by
    rw [mem1]
    unfold ScriptHash.redeeming
    have at_ (o : Nat) : w.a.sp - word 256 + BitVec.ofNat 64 (96 + o) =
        w.a.sp - word 256 + word 96 + BitVec.ofNat 64 o := by
      rw [BitVec.ofNat_add, word, ← BitVec.add_assoc]
    exact ((Changes.store (.head _) (off := 120) (by decide) (at_ 120) _ _).trans
      (Changes.store (.head _) (off := 0) (by decide) (at_ 0) _ _)).trans
      (Changes.store (.head _) (off := 16) (by decide) (at_ 16) _ _)
  have keep (o : Nat) (fits : o + 8 ≤ 296) (gap : o + 8 ≤ 96 ∨ 224 ≤ o) :
      readLE m1 (w.a.sp - word 256 + word o) 8 = readLE heap (w.a.sp - word 256 + word o) 8 :=
    writes.read (.single (low.clear (off := o) (l := 96) (n := 128) (by omega) fits
      (show 96 + 128 ≤ 296 by decide)))
  have zero (y : Word) : y + word 0 = y := BitVec.add_zero y
  have k0 := keep 0 (by decide) (by decide)
  have h0 := keep (256 + 0) (by decide) (by decide)
  have h32 := keep (256 + 32) (by decide) (by decide)
  rw [zero] at k0
  rw [up, zero] at h0
  rw [up] at h32
  have free (rs : List (Word × Nat)) : GoSpent j.H w.a.sp rs 0 heap m1 := by
    refine .below M.frames.frame (k := 160) (n := 128) ?_ (by have := M.frames.area.1; omega)
      (by decide)
    rwa [show w.a.sp - word 160 = w.a.sp - word 256 + word 96 by
      rw [word, word, word]
      bv_omega]
  refine ⟨pc1, link1, sp1, g1.trans thread, nil1, arg1, len1, cap1, ?_, free _, mem1⟩
  exact M.late (more := 0) (free _)
    ⟨k0.trans M.keeps.1, (keep 248 (by decide) (by decide)).trans M.keeps.2.1,
      (keep 264 (by decide) (by decide)).trans M.keeps.2.2⟩ ⟨h0.trans M.hold.1, h32.trans M.hold.2⟩

/-- The three words that Step stores for the redeem script. -/
theorem redeeming_reads (m : Memory) (f data len cap : Word) :
    readLE (ScriptHash.redeeming m f data len cap) (f + 216) 8 = data ∧
      readLE (ScriptHash.redeeming m f data len cap) (f + 96) 8 = len ∧
      readLE (ScriptHash.redeeming m f data len cap) (f + 112) 8 = cap := by
  unfold ScriptHash.redeeming
  refine ⟨?_, ?_, Scan.read_eight _ _ _⟩ <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- Step parses the redeem script. -/
theorem Middle.parses (M : Middle j w (btcdRV64ExecuteLoopBase + word 40) link q (x :: rest) cost m
      heap) (N : TurnNeeds j lib S) (code : ∀ v m, j.extra v.I m → RedeemCode (ground j v m) lib)
    (pay : ∀ n ≤ 128, j.H.charge n + j.H.charge 24 ≤ j.fee) (need : 328 ≤ j.need)
    (room : j.fee ≤ j.H.room heap) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (nil : r 10 = 0) {s : State} (start : s.mem = m) :
    Served j.p lib (fun t => (¬Spend.Parses x.bytes ∧ Broke j w link s t) ∨
      (Spend.Parses x.bytes ∧
        Checked j w (btcdRV64ExecuteLoopBase + word 40) link q x rest cost m heap t))
      ⟨btcdRV64EngineStepBase + 422, r, heap⟩ := by
  have same := (M.ready.stretch (turn_spent (w := w) M.spent)).1
  have extra := j.steady _ _ _ heap M.ready.extra fun x mem => ⟨mem, same x mem⟩
  refine Served.block (M.parse_asks (N.version _ _ extra) stack thread nil)
    fun ⟨pc1, r1, m1⟩ ⟨pc1, link1, sp1, g1, nil1, arg1, len1, cap1, M1, spent1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 nil1 arg1 len1 cap1 M1 spent1 mem1
  subst pc1
  let v : Visit := ⟨0, ⟨0, 0, []⟩, 0, w.st, w.a, w.g, w.I, w.conds, w.room⟩
  have same1 := (M.ready.stretch (turn_spent (w := w) M1.spent)).1
  have extra1 := j.steady _ _ _ m1 M.ready.extra fun x mem => ⟨mem, same1 x mem⟩
  have C : RedeemCode (ground j v m1) lib := code v m1 extra1
  have item : x.At j.p w.I m1 := M1.saved.stack.2.2.2 x (.head _)
  obtain ⟨span, contents, short, fits, small⟩ := item
  have capNat : (word x.cap).toNat = x.cap := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have deep : j.need + 256 ≤ w.a.depth := M.ready.area.1
  have low : GoFrame j.p j.H ⟨w.a.sp - word 256, w.a.depth - 256, 296⟩ w.g w.I m1 m1 :=
    M1.frames.lower
  refine ScriptHash.parsesRun (G := ground j v m1) (a := ⟨w.a.sp - word 256, w.a.depth - 256, 296⟩)
    (fee := j.fee) (link := btcdRV64EngineStepBase + 480) C.parse low
    (by dsimp only; omega) le_rfl (C.tables span) link1 (by decide) sp1 g1 nil1 arg1 len1 cap1
    (span.mono fun _ s => s.2) contents (by omega) (by rw [capNat]; exact fits)
    (by rw [capNat]; exact small) pay
    (by have : j.H.room heap ≤ j.H.room m1 + 0 := spent1.grown.room; exact le_trans room this)
    fun ⟨pc2, r2, m2⟩ at2 sp2 g2 verdict spent2 => ?_
  dsimp only at at2 sp2 g2 verdict spent2
  subst at2
  have inner : GoSpent j.H (w.a.sp - word 256) (slots (w.a.sp - word 256) :: []) j.fee m1 m2 :=
    spent2.mono fun p one => by
      obtain rfl := List.mem_singleton.mp one
      exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 16 ≤ 40 by decide⟩
  have M2 := M1.called inner nofun
  by_cases parsed : Spend.Parses x.bytes
  swap
  · have bad : r2 10 ≠ 0 := fun nil => parsed (verdict.mp nil)
    have down : (w.a.sp - word 256).toNat % 8 = 0 := M2.frames.spans.2.2
    exact (M2.breaks N start (r := r2) (Stepping.unparsed M2.frames.step.2.2 M2.frames.step.1 bad
      sp2 M2.keeps.1 (slot_first 8 M2.frames.spans.1 down (by decide) (by decide))) g2 bad).mono
      fun t broke => .inl ⟨parsed, broke⟩
  have keep (o : Nat) (fits : o + 8 ≤ 296) (gap : 24 ≤ o) :
      readLE m2 (w.a.sp - word 256 + word o) 8 = readLE m1 (w.a.sp - word 256 + word o) 8 :=
    spent2.read (low.slot fits) (.single (low.clear (off := o) (l := 8) (n := 16) (by omega) fits
      (show 8 + 16 ≤ 296 by decide)))
  obtain ⟨h1, h2, h3⟩ := redeeming_reads heap (w.a.sp - word 256) x.ptr (word x.bytes.length)
    (word x.cap)
  rw [← mem1] at h1 h2 h3
  refine .done (.inr ⟨parsed, rfl, sp2, g2, verdict.mpr parsed, M2, ?_, ?_⟩)
  · exact ((spent1.trans (spent_up M1.frames.frame (by decide) M1.frames.area.1 inner)).weaken
      (Nat.zero_add _).le)
  · exact ⟨(keep 216 (by decide) (by decide)).trans h1, (keep 96 (by decide) (by decide)).trans h2,
      (keep 112 (by decide) (by decide)).trans h3⟩

end BtcLean.Impl.ISA.RV64.Loop
