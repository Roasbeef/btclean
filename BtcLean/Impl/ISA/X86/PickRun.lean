import BtcLean.Impl.ISA.X86.LaxNumbers
import BtcLean.Impl.ISA.X86.PickBlocks
import BtcLean.Impl.ISA.X86.StackFault

/-!
  # OP_PICK in btcd on x86-64

  Checked claim: btcd's function for OP_PICK does what the rule of the opcode
  says. It returns an error for an empty stack, for an operand that is not a
  number of at most four bytes, and for an index outside the stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages

variable {j : Job} {lib : Library} {d : Nat}

/-- btcd's OP_PICK. -/
theorem pick_runs (deep : 328 + d ≤ j.need ∧ 392 ≤ j.need) (fee : 2 * j.H.charge 24 ≤ j.fee)
    (code : ∀ (v : Visit) m, j.extra v.I m →
      Linked j.p v.I m (btcdAMD64OpPickBase, btcdAMD64OpPick))
    (needs : ∀ (v : Visit) m, j.extra v.I m → PopCode j.p lib j.H d v.I m) :
    Handles j lib btcdAMD64OpPickBase opcodeArgs 121 := by
  refine StackRuns.runs (rule := pickRule false) ?_ (pick_rules _).1
  intro v s op e
  have g := e.given
  have text := code v _ g.extra
  have pop := needs v _ g.extra
  have needs := pop.stack
  have user := needs.slices.user
  obtain ⟨items, o⟩ := e.opened (n := 40) text (by decide)
  have room := o.room
  have few := o.few
  have wide : j.pl.rows < 2 ^ 31 := g.holds.engine.short
  suffices Served j.p lib (fun t => Back s t ∧ Shuffled j.H (s.regs 4) j.pl.vm j.pl.main j.pl.rows
      40 (2 * j.H.charge 24) s.mem (t.regs 0) t.mem (picked false items)) s by
    refine this.mono fun t ⟨back, out⟩ => ⟨back, ?_⟩
    rw [e.run.stack] at out
    refine g.moved o.stack ?_ (fun ys => picked_mem) le_rfl fee out
    rw [o.bytes]
    exact picked_rule _ _ _
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := Pick.layout) (d := j.need - 120)
    o.enter (show 120 + (j.need - 120) ≤ j.need by omega) (by decide) o.owned o.holds
  refine .block (Pick.asks b.stage text user (by omega) run e.args.2.2.2.2
    (by simpa using g.holds.engine.read.field 0 1 (by decide))) fun u ⟨m, k, at_, r0⟩ => ?_
  refine (b.turn k).popInt at_ pop (lax_numbers g) (fun x mem => o.stack.2.2.2 x mem) (by omega)
    (by decide) r0 (by omega) (by simp [Segwit.Avoid, Layout.top]) (by decide)
    (fun t x ys n eq number run value nil next => ?_) fun t bad run err next => ?_
  · subst eq
    have small := Handler.read_small number
    refine .block (Pick.finds next text user run value nil small) fun u ⟨mem, way⟩ => ?_
    rw [← mem] at next
    rcases way with ⟨out, run⟩ | ⟨⟨low, high⟩, run, r2, r8, r0⟩
    · have bare := next.stage.forget (l' := [(120, 8, readLE s.mem (s.regs 4) 8)]) (by simp)
      refine .block (Pick.complains bare text user (by omega) run)
        fun u ⟨m, ptr, k, at_, r0, r3⟩ => ?_
      refine (bare.turn k).fault at_ needs (by omega) (by decide) r0 r3 (by decide) (by decide)
        (by omega) fun t run fault last => ?_
      refine .block (Pick.refuses last text user o.enter.canonical run)
        fun v ⟨run, same, r0⟩ => .done ?_
      rw [← same] at last
      have ⟨back, spent⟩ := close last run
      refine ⟨back, spent.spent.wider (fun _ mem => mem) (by omega), ?_⟩
      rw [picked_cons number, StackMoves.nip_none out, r0]
      exact (by decide : TokenizerImages.btcdAMD64ErrorITabBase ≠ 0)
    obtain ⟨hi, x, lo, rfl, size, nip⟩ := StackMoves.nip_split low high
    have index : u.regs 0 = Tokenizer.word hi.length := by
      rw [r0, size, Tokenizer.word, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg low]
    refine .block (Pick.reads next text user run r2 r8 index)
      fun u ⟨mem, run, r2, ptr, len, cap⟩ => ?_
    rw [← mem] at next
    refine .block (Pick.pushes next text user needs.slices.quiet o.enter.canonical run r2 ptr len
      cap (by rw [List.length_cons] at few; omega)) fun v ⟨run, nil, last⟩ => .done ?_
    have ⟨back, spent⟩ := close last.stage run
    refine ⟨back, spent.spent.wider (fun _ mem => mem) (by omega), ?_⟩
    rw [picked_cons number, nip]
    exact ⟨nil, last.holds⟩
  refine .block (Pick.fails (next.forget (by simp)) text user o.enter.canonical run err)
    fun v ⟨run, same, r0⟩ => .done ?_
  rw [← same] at next
  have ⟨back, spent⟩ := close next run
  refine ⟨back, spent.spent.wider (fun _ mem => mem) (by omega), ?_⟩
  rw [picked_bad bad, r0]
  exact err

end BtcLean.Impl.ISA.X86.Loop
