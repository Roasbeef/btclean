import BtcLean.Impl.ISA.X86.PopCall
import BtcLean.Impl.ISA.X86.ScriptNumber

/-!
  # The removal of a number from the stack on x86-64

  btcd's PopInt removes the top item of the main stack with nipN and passes it
  to MakeScriptNum with the limit of four bytes. Consensus does not require the
  minimal encoding, so the flag for it is off.

  Checked claims:
  * Every run with a top item of at most four bytes removes the item and
    returns its Script number without an error.
  * Only the length of the stack and the argument slot of PopInt change.
-/

namespace BtcLean.Impl.ISA.X86.PopNumber

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum (decode)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64StackPopIntBase

/-- The frame of the routine and its argument slot. -/
abbrev layout : Layout := ⟨48, 8⟩

variable {p : Permissions} {H : GoHeap} {sp g stk main ptr cap link : Word} {depth n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {bytes : List UInt8} {cost : Nat}

/-- The routine asks nipN for the top item. -/
theorem ask (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64StackPopInt)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 48) g s) (at_ : s.regs 0 = stk) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(56, 8, stk), (48, 8, link)] 0 m ∧
      Enters btcdAMD64NipNBase (here + 27) sp g m u ∧ u.regs 0 = stk ∧ u.regs 3 = 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 48 40 [(48, 8, link)]
  simp only [at_]
  go_put user code h text 56 8 stk rfl
  go_step text run [at_]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, at_, rfl⟩

/-- The item goes to MakeScriptNum with the limit of four bytes. -/
theorem submit (h : Kept p H layout sp g depth I start first [(56, 8, stk), (48, 8, link)] cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64StackPopInt)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 27) sp g s) (fine : s.regs 7 = 0)
    (minimal : UserSpan p.readable (stk + 24) 1 ∧ readLE s.mem (stk + 24) 1 = 0) :
    CheckedArrives p s fun u => Enters btcdAMD64MakeScriptNumBase (here + 70) sp g s.mem u ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 ∧ u.regs 6 = 4 ∧ u.regs 7 = 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [fine]
  rw [ite_eq_left (by decide)]
  go_step text run [known% h 56 8 stk, minimal.2]
  exact ⟨h.get user 56 8 (by decide), minimal.1, h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The routine returns the number and the error of MakeScriptNum. -/
theorem leave (h : Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64StackPopInt)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 70) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 0 ∧ u.regs 3 = s.regs 3 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 48#64) 8 = link := h.holds (48, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- Every run with a top item of at most four bytes removes it and returns its
Script number. -/
theorem popInt_run (enter : GoEnter p H depth 16 here btcdAMD64StackPopInt I start s)
    (code : Linked p I start (here, btcdAMD64StackPopInt))
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN))
    (number : Linked p I start (btcdAMD64MakeScriptNumBase, btcdAMD64MakeScriptNum))
    (user : Canonical p) (deep : 192 ≤ depth) (at_ : s.regs 0 = stk)
    (header : Source p H ⟨s.regs 4, depth, 16⟩ s.mem stk 8) (table : readLE s.mem stk 8 = main)
    (own : GoOwned p H ⟨s.regs 4, depth, 16⟩ I (stk + 8) 8 s.mem)
    (size : readLE s.mem (stk + 8) 8 = word (n + 1)) (small : n + 1 < 2 ^ 31)
    (slot : Source p H ⟨s.regs 4, depth, 16⟩ s.mem (main + word (24 * n)) 24)
    (item : SliceAt s.mem (main + word (24 * n)) ptr (word bytes.length) cap)
    (minimal : Source p H ⟨s.regs 4, depth, 16⟩ s.mem (stk + 24) 1 ∧
      readLE s.mem (stk + 24) 1 = 0)
    (source : Source p H ⟨s.regs 4, depth, 16⟩ s.mem ptr bytes.length)
    (stored : Stored ptr bytes s.mem) (away : DisjointRead (stk + 8) 8 ptr bytes.length)
    (few : bytes.length ≤ 4) :
    CheckedArrives p s fun t => Back s t ∧ t.regs 0 = BitVec.ofInt 64 (decode bytes) ∧
      t.regs 3 = 0 ∧ readLE t.mem (stk + 8) 8 = word n ∧
      GoEffect p writerAssert H (s.regs 4) [(stk + 8, 8), (s.regs 4 + 8, 8)] 0 s.mem t.mem := by
  obtain ⟨sp, down, run, b, finish⟩ := Stage.place (L := layout) (d := depth - 48)
    (rs := [(stk + 8, 8)]) enter (show 48 + (depth - 48) ≤ depth by omega) (by decide)
  have held := enter.frame.held
  have fits : layout.top ≤ 48 + 16 := by decide
  have inner {a : Word} {k : Nat} (h : Source p H ⟨s.regs 4, depth, 16⟩ s.mem a k) :
      Source p H ⟨s.regs 4 - word layout.frame, depth - 48, layout.top⟩ s.mem a k :=
    h.callee (k := 48) held (by dsimp only; omega) fits
  have own := own.callee (k := 48) (d := depth - 48) (top := layout.top) enter.frame
    (by dsimp only; omega) fits
  have header := inner header
  have slot := inner slot
  have source := inner source
  have minimal := And.intro (inner minimal.1) minimal.2
  change GoOwned p H ⟨s.regs 4 - word layout.frame, depth - 48, layout.top⟩ I (stk + 8) 8 s.mem
    at own
  rw [down] at header slot source minimal own
  refine arrives_bind (ask b.kept code user (by omega) run at_) fun t ⟨m, k, at1, t0, t3⟩ => ?_
  have b := b.turn k
  have still {a : Word} {c : Nat} (h : Source p H ⟨sp, depth - 48, layout.top⟩ s.mem a c) :
      Source p H ⟨sp, depth - 48, layout.top⟩ m a c ∧ readLE m a c = readLE s.mem a c :=
    ⟨k.source h, k.word h⟩
  have part (off : Nat) (le : off + 8 ≤ 24) := k.load slot off 8 le
  refine arrives_bind (b.removed (.head _) at1 (by decide) nip user (by omega) t0 t3
    (still header).1 ((still header).2.trans table) (own.after k.effect.grown)
    ((still (.owned own)).2.trans size) small (still slot).1
    ⟨(part 0 (by decide)).trans item.1, (part 8 (by decide)).trans item.2.1,
      (part 16 (by decide)).trans item.2.2⟩ (of_decide_eq_true rfl) (by decide))
    fun u ⟨⟨run, u0, u3, _, u7⟩, e, b, value⟩ => ?_
  have spare {a : Word} {c : Nat} (h : Source p H ⟨sp, depth - 48, layout.top⟩ s.mem a c)
      (off : DisjointRead (stk + 8) 8 a c) :
      Clear ([(stk + 8, 8)] ++ [(sp, 16)]) a c := fun r mem => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact off
    simpa [word] using b.kept.frame.held.apart (off := 0) h.2.2
      (show 0 + 16 ≤ layout.top by decide)
  have gap : DisjointRead (stk + 8) 8 (stk + 24) 1 := DisjointRead.atOffsets stk (by decide)
  refine arrives_bind (submit b.kept code user (by omega) run u7 ⟨user.read minimal.1.1,
    (e.read (still minimal.1).1.2.1 (spare minimal.1 gap)).trans
      ((still minimal.1).2.trans minimal.2)⟩) fun v ⟨at2, v0, v3, v6, v7⟩ => ?_
  have pointer : v.regs 0 = ptr := v0.trans u0
  have now : Source p H ⟨sp, depth - 48, layout.top⟩ u.mem ptr bytes.length :=
    ⟨source.1, (still source).1.2.1.mono fun _ s => s.grown e.grown, source.2.2⟩
  have k2 := b.kept.entered at2 (by omega)
  refine arrives_bind (ScriptNumber.number_run (bytes := bytes) (depth := depth - 56)
    (at2.enter b.kept.frame number (by omega) (by decide) (by decide)) number user (by omega)
    (by rw [pointer]; exact b.kept.passes at2 (by omega) (by decide) now)
    (fun i hi => by
      rw [pointer, k2.same now i hi]
      exact (e.kept _ ((still source).1.2.1.2 i hi) fun r mem =>
        spare source away r mem i hi).trans ((k.same source i hi).trans (stored i hi)))
    (v3.trans u3) few v6 (by rw [v7]; decide))
    fun w ⟨back, w0, w3, effect⟩ => ?_
  have k3 := b.kept.called at2 (by omega) effect (of_decide_eq_true rfl) (by decide)
  have b := b.turn (k3.forget (l' := [(48, 8, _)])
    (List.forall_mem_singleton.mpr (.tail _ (.head _))))
  refine arrives_mono (leave b.kept code user enter.canonical (at2.back back))
    fun x ⟨run, mem, x0, x3⟩ => ?_
  have ⟨back, effect'⟩ := finish (mem ▸ b) run
  refine ⟨back, x0.trans w0, x3.trans w3, ?_, effect'⟩
  rw [mem]
  exact (k3.word (.owned (own.after (k.effect.grown.trans e.grown)))).trans value

end BtcLean.Impl.ISA.X86.PopNumber
