import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.BufferFrame
import BtcLean.Impl.ISA.RV64.GoMove
import BtcLean.Impl.ISA.RV64.Stub
import BtcLean.Impl.ISA.TagImages

/-!
  # Hash.SetBytes of chainhash on RV64

  SetBytes checks that a slice has 32 bytes and copies it to the hash. The
  compiler tests whether the two addresses are the same before it calls
  runtime.memmove.

  Checked claims:
  * For a slice of 32 bytes every run copies the bytes and returns a nil error.
    Apart from the runtime only the hash and the argument slots change.
-/

namespace BtcLean.Impl.ISA.RV64.HashSet

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64HashSetBytesBase

/-- The frame of the function and its four argument slots. -/
abbrev layout : Layout := ⟨80, 32⟩

/-- The trampoline from the package chainhash to the byte move. -/
abbrev moveJump : Word × Array (BitVec 8) :=
  (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline)

/-- The trampoline continues at the byte move. -/
theorem move_stub : Stub moveJump btcdRV64MemmoveBase := by
  stub_run

variable {p : Permissions} {lib : Library} {H : GoHeap} {rs : List (Word × Nat)}
  {sp g src dst link : Word} {depth cost : Nat} {I : Word → Prop} {start first : Memory}
  {s : State}

local notation "On" => Stage p H layout rs sp g depth I start first

/-- The function checks the length and calls runtime.memmove, or it is done
because the two addresses are the same. -/
theorem ask (b : On [] cost s.mem) (code : Linked p I start (here, btcdRV64HashSetBytes))
    (jump : Linked p I start moveJump) (run : Runs here (sp + word 80) g s)
    (back : s.regs 1 = link) (r10 : s.regs 10 = dst) (r11 : s.regs 11 = src)
    (r12 : s.regs 12 = 32) (read : Span p.readable dst 1) :
    CheckedArrives p s fun u => On [(0, 8, link)] cost u.mem ∧
      (Enters btcdRV64MemmoveBase (here + 66) sp g u.mem u ∧ u.regs 10 = dst ∧ u.regs 11 = src ∧
          u.regs 12 = 32 ∨
        Runs (here + 66) sp g u ∧ src = dst) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_open code b text run 80 80 back
  rv_step text run []
  desk_lose code b text 96 8
  rv_step text run [r12]
  rw [ite_eq_right (by decide)]
  refine from_pc (a := here + 50#64) rfl ?_
  rv_step text run [r10, r11]
  refine ⟨⟨Nat.mod_one _, read⟩, ?_⟩
  by_cases same : src = dst
  · rw [ite_eq_left (by simp [same])]
    exact ⟨_, .refl, b, .inr ⟨⟨rfl, rfl, run.thread⟩, same⟩⟩
  rw [ite_eq_right (by simpa using Ne.symm same)]
  refine from_pc (a := here + 58#64) rfl ?_
  rv_step text run [r10, r11]
  refine from_pc (a := btcdRV64MemmoveTrampolineBase) (by dsimp only; decide) ?_
  refine move_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, .inl ⟨⟨⟨rfl, rfl, run.thread⟩, rfl, rfl⟩, r10, r11, rfl⟩⟩

/-- The function returns a nil error. -/
theorem leave (b : On [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64HashSetBytes)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 66) sp g s) :
    CheckedArrives p s fun u =>
      Runs link (sp + word 80) g u ∧ u.regs 10 = 0 ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨saved, access⟩ := b.kept.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [saved, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- Every run for a slice of 32 bytes copies it to the hash. -/
theorem set_run (enter : GoEnter p H depth 40 here btcdRV64HashSetBytes I start s)
    (code : Linked p I start (here, btcdRV64HashSetBytes)) (jump : Linked p I start moveJump)
    (move : Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove)) (moves : Moves p lib)
    (deep : 80 ≤ depth) (r10 : s.regs 10 = dst) (r11 : s.regs 11 = src) (r12 : s.regs 12 = 32)
    (own : GoOwned p H ⟨s.regs 2, depth, 40⟩ I dst 32 s.mem)
    (source : Source p H ⟨s.regs 2, depth, 40⟩ s.mem src 32) :
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      ShaReply.argument t.mem dst 32 = ShaReply.argument s.mem src 32 ∧
      GoEffect p writerAssert H (s.regs 2) [(dst, 32), (s.regs 2 + 8, 32)] 0 s.mem t.mem) s := by
  obtain ⟨sp, base, run, b, close⟩ := Stage.place (L := layout) (d := depth - 80)
    (rs := [(dst, 32)]) enter (show 80 + (depth - 80) ≤ depth by omega) (by decide)
  have seat : (StackArea.mk (s.regs 2) depth 40).callee 80 (depth - 80) layout.top =
      ⟨sp, depth - 80, layout.top⟩ := by rw [← base]; rfl
  have fits : layout.top ≤ 80 + 40 := by decide
  have inner := own.callee (k := 80) (d := depth - 80) enter.frame (by dsimp only; omega) fits
  have below := source.callee (k := 80) (d := depth - 80) enter.frame.held
    (by dsimp only; omega) fits
  rw [seat] at inner below
  -- The return at the state `t`.
  have done {t : State} (b : Stage p H layout [(dst, 32)] sp (s.regs 27) (depth - 80) I start s.mem
      [(0, 8, s.regs 1)] 0 t.mem) (run : Runs (here + 66) sp (s.regs 27) t)
      (copied : ShaReply.argument t.mem dst 32 = ShaReply.argument s.mem src 32) :
      Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
        ShaReply.argument t.mem dst 32 = ShaReply.argument s.mem src 32 ∧
        GoEffect p writerAssert H (s.regs 2) [(dst, 32), (s.regs 2 + 8, 32)] 0 s.mem t.mem) t :=
    .block (leave b code enter.even run) fun v ⟨run, zero, same⟩ => .done (by
      rw [← same] at b
      have ⟨back, effect⟩ := close b run
      exact ⟨back, zero, by rwa [same], effect⟩)
  have b0 : Stage p H layout [] sp (s.regs 27) (depth - 80) I start s.mem [] 0 s.mem :=
    ⟨b.kept, .refl⟩
  refine Served.block (ask b0 code jump run rfl r10 r11 r12
    (by simpa [word] using own.read.field 0 1 (by decide))) fun u ⟨b1, ends⟩ => ?_
  have keep : ShaReply.argument u.mem src 32 = ShaReply.argument s.mem src 32 := by
    unfold ShaReply.argument
    congr 1
    funext i
    exact congrArg UInt8.ofBitVec (b1.same below nofun i.val i.isLt)
  have b1 := b1.widen (qs := [(dst, 32)]) nofun
  rcases ends with ⟨at_, u10, u11, u12⟩ | ⟨run, rfl⟩
  · have size : (u.regs 12).toNat = 32 := by rw [u12]; rfl
    have own1 := inner.after b1.effect.grown
    refine moves.run ⟨at_.run.pc, move.now b1.kept.frame, by rw [at_.link]; decide,
      by rw [u11, size]; exact source.1, by rw [u10, size]; exact own.write⟩ fun t reply => ?_
    have moved := reply.mem
    rw [u10, u11] at moved
    have writes : Changes [(dst, 32)] u.mem t.mem := by
      rw [moved]
      exact .framed (by rw [← size]; exact LegacyBuffer.move_frame _ _ _ _)
        (List.mem_singleton_self _)
    have b2 := b1.step (own1.own (List.mem_singleton_self _) writes) (fun _ mem => mem)
      fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact own1
    refine done b2 (at_.back ⟨reply.pc, reply.stack, reply.thread⟩) (Eq.trans ?_ keep)
    unfold ShaReply.argument
    congr 1
    funext i
    rw [moved, LegacyBuffer.move_byte i.val (by rw [size]; exact i.isLt)]
  exact done b1 run keep

end BtcLean.Impl.ISA.RV64.HashSet
