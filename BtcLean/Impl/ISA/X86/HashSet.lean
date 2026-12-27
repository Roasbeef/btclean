import BtcLean.Impl.ISA.TagImages
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # Hash.SetBytes of chainhash on x86-64

  SetBytes checks that a slice has 32 bytes and copies it to the hash. The
  compiler tests whether the two addresses are the same before it calls
  runtime.memmove.

  Checked claims:
  * For a slice of 32 bytes every run copies the bytes and returns a nil error.
    Apart from the runtime only the hash and the argument slots change.
-/

namespace BtcLean.Impl.ISA.X86.HashSet

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64HashSetBytesBase

/-- The frame of the function and its four argument slots. -/
abbrev layout : Layout := ⟨80, 32⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g src dst link : Word}
  {depth : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The function checks the length and calls runtime.memmove, or it is done
because the two addresses are the same. -/
theorem ask (h : Kept p H layout sp g depth I start first [(80, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64HashSetBytes)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 80) g s) (dstAt : s.regs 0 = dst) (srcAt : s.regs 3 = src)
    (size : s.regs 1 = 32) (read : UserSpan p.readable dst 1) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(80, 8, link)] 0 m ∧
      ((Enters btcdAMD64MemmoveBase (here + 47) sp g m u ∧ u.regs 0 = dst ∧ u.regs 3 = src ∧
          u.regs 1 = 32) ∨
        Runs (here + 47) sp g u ∧ u.mem = m ∧ src = dst) := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 80 72 [(80, 8, link)]
  go_spill user code k text 96 8
  go_step text run [size]
  rw [ite_eq_right (by decide)]
  go_step text run [dstAt, srcAt]
  refine ⟨read, ?_⟩
  by_cases same : src = dst
  · rw [ite_eq_left (by simpa using same)]
    exact ⟨by dsimp only; decide, _, .refl, _, k,
      .inr ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl, same⟩⟩
  rw [ite_eq_right (by simpa using same)]
  go_step text run [dstAt, srcAt]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    .inl ⟨⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, dstAt, srcAt, rfl⟩⟩

/-- The function returns a nil error. -/
theorem leave (h : Kept p H layout sp g depth I start first [(80, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64HashSetBytes)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 47) sp g s) :
    CheckedArrives p s fun u =>
      Runs link (sp + word 88) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 80#64) 8 = link := h.holds (80, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [ret]
  exact ⟨h.get user 72 8 (by decide), h.get user 80 8 (by decide),
    canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- Every run for a slice of 32 bytes copies it to the hash. -/
theorem set_run (enter : GoEnter p H depth 40 here btcdAMD64HashSetBytes I start s)
    (code : Linked p I start (here, btcdAMD64HashSetBytes))
    (move : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)) (user : Canonical p)
    (copies : Copies p lib H) (deep : 88 ≤ depth) (dstAt : s.regs 0 = dst)
    (srcAt : s.regs 3 = src) (len : s.regs 1 = 32)
    (own : GoOwned p H ⟨s.regs 4, depth, 40⟩ I dst 32 s.mem)
    (source : Source p H ⟨s.regs 4, depth, 40⟩ s.mem src 32) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      ShaReply.argument t.mem dst 32 = ShaReply.argument s.mem src 32 ∧
      GoEffect p writerAssert H (s.regs 4) [(dst, 32), (s.regs 4 + 8, 32)] 0 s.mem t.mem) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := depth - 80)
    (rs := [(dst, 32)]) enter (show 80 + (depth - 80) ≤ depth by omega) (by decide)
  have fits : layout.top ≤ 80 + 40 := by decide
  have inner := own.callee (k := 80) (d := depth - 80) enter.frame (by dsimp only; omega) fits
  have below := source.callee (k := 80) (d := depth - 80) enter.frame.held
    (by dsimp only; omega) fits
  -- The return after the copy at the state `t`.
  have done {t : State} (b : Stage p H layout [(dst, 32)] (s.regs 4 - word layout.frame)
      (s.regs 14) (depth - 80) I start s.mem [(80, 8, readLE s.mem (s.regs 4) 8)] 0 t.mem)
      (run : Runs (here + 47) (s.regs 4 - word layout.frame) (s.regs 14) t)
      (copied : ShaReply.argument t.mem dst 32 = ShaReply.argument s.mem src 32) :
      Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
        ShaReply.argument t.mem dst 32 = ShaReply.argument s.mem src 32 ∧
        GoEffect p writerAssert H (s.regs 4) [(dst, 32), (s.regs 4 + 8, 32)] 0 s.mem t.mem) t :=
    .block (leave b.kept code user enter.canonical run) fun v ⟨run, zero, same⟩ => .done (by
      rw [← same] at b
      have ⟨back, effect⟩ := close b run
      exact ⟨back, zero, by rwa [same], effect⟩)
  have keep {m : Memory} (k : Kept p H layout (s.regs 4 - word layout.frame) (s.regs 14)
      (depth - 80) I start s.mem [(80, 8, readLE s.mem (s.regs 4) 8)] 0 m) :
      ShaReply.argument m src 32 = ShaReply.argument s.mem src 32 := by
    unfold ShaReply.argument
    congr 1
    funext i
    exact congrArg UInt8.ofBitVec (k.same below i.val i.isLt)
  refine Served.block (ask b.kept code user (by omega) run dstAt srcAt len
    (user.read (by simpa [word] using own.read.field 0 1 (by decide))))
    fun u ⟨m, k1, ends⟩ => ?_
  have b1 := b.turn k1
  rcases ends with ⟨at_, u0, u3, u1⟩ | ⟨run, mem, rfl⟩
  · have own1 := inner.after k1.effect.grown
    have hidden := at_.hidden b1.kept.frame (by omega)
    have size : (u.regs 1).toNat = 32 := by rw [u1]; rfl
    refine (copies I start u
      (at_.enter b1.kept.frame move (by omega) (by decide) (by decide))
      (by rw [u3, size]; exact source.1) (by rw [u0, size]; exact own.write)
      (by
        rw [u0, size]
        exact (at_.owned b1.kept.frame (d := 0) (slots := 8) (by omega) (by decide) own1).off)).run
      fun t ⟨back, moved⟩ => ?_
    rw [u0, u3] at moved
    have writes : Changes [(dst, 32)] u.mem t.mem := by
      rw [moved]
      exact .framed (by rw [← size]; exact LegacyBuffer.move_frame _ _ _ _)
        (List.mem_singleton_self _)
    have e : GoEffect p writerAssert H (s.regs 4 - word layout.frame) [(dst, 32)] 0 m t.mem := by
      simpa using (hidden.mono (by simp)).trans ((own1.after hidden.grown).own
        (List.mem_singleton_self _) writes)
    have b2 := b1.step e (fun _ mem => mem) fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact own1
    refine done b2 (at_.back back) (Eq.trans ?_ (keep k1))
    unfold ShaReply.argument
    congr 1
    funext i
    rw [moved, LegacyBuffer.move_byte i.val (by rw [size]; exact i.isLt)]
    exact congrArg UInt8.ofBitVec (hidden.kept _ ((k1.source below).2.1.2 i.val i.isLt) nofun)
  exact done (by rw [mem]; exact b1) run (by rw [mem]; exact keep k1)

end BtcLean.Impl.ISA.X86.HashSet
