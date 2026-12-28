import BtcLean.Impl.ISA.RV64.HashSet
import BtcLean.Impl.ISA.RV64.HashStubs
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.TaprootImages

/-!
  # The code of chainhash.TaggedHash on RV64

  TaggedHash looks the tag up in a map of precomputed digests. If the tag is
  not there, it hashes the tag. It then feeds the digest of the tag twice to a
  SHA-256 state in its own frame, and after that every message of its list.

  Checked claims:
  * Every block between two calls runs, for a list of one message.
-/

namespace BtcLean.Impl.ISA.RV64.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.RV64.Stub (singleJump single_stub)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (quad quad_words words)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64TaggedHashBase

/-- The frame of the function and its six argument slots. -/
abbrev layout : Layout := ⟨296, 48⟩

/-- The trampoline to the lookup in the map. -/
abbrev lookJump : Word × Array (BitVec 8) :=
  (btcdRV64MapAccess2FastStrTrampolineBase, btcdRV64MapAccess2FastStrTrampoline)

/-- The trampoline to the method Reset of a SHA-256 state. -/
abbrev resetJump : Word × Array (BitVec 8) :=
  (btcdRV64ShaResetTrampolineBase, btcdRV64ShaResetTrampoline)

/-- The trampoline to the method Write of a SHA-256 state. -/
abbrev writeJump : Word × Array (BitVec 8) :=
  (btcdRV64ShaWriteTrampolineBase, btcdRV64ShaWriteTrampoline)

/-- The trampoline to the method Sum of a SHA-256 state. -/
abbrev sumJump : Word × Array (BitVec 8) :=
  (btcdRV64ShaSumTrampolineBase, btcdRV64ShaSumTrampoline)

/-- It continues at the lookup. -/
theorem look_stub : Stub lookJump btcdRV64MapAccess2FastStrBase := by stub_run

/-- It continues at Reset. -/
theorem reset_stub : Stub resetJump btcdRV64ShaResetBase := by stub_run

/-- It continues at Write. -/
theorem write_stub : Stub writeJump btcdRV64ShaWriteBase := by stub_run

/-- It continues at Sum. -/
theorem sum_stub : Stub sumJump btcdRV64ShaSumBase := by stub_run

/-- The saved arguments: the tag, the list of messages and its length. -/
abbrev saved (tag len cap list link : Word) : Fields :=
  [(312, 8, len), (320, 8, cap), (328, 8, list), (336, 8, 1), (304, 8, tag), (0, 8, link)]

/-- The 15 words of the SHA-256 state at the offset 152. -/
abbrev state (v : Nat → Word) : Fields :=
  [(152, 8, v 0), (160, 8, v 1), (168, 8, v 2), (176, 8, v 3), (184, 8, v 4), (192, 8, v 5),
    (200, 8, v 6), (208, 8, v 7), (216, 8, v 8), (224, 8, v 9), (232, 8, v 10), (240, 8, v 11),
    (248, 8, v 12), (256, 8, v 13), (264, 8, v 14)]

variable {p : Permissions} {H : GoHeap} {sp g a tag len cap list link : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- The function saves its arguments and looks up the tag. -/
theorem ask (b : On [] cost s.mem) (code : Linked p I start (here, btcdRV64TaggedHash))
    (jump : Linked p I start lookJump) (run : Runs here (sp + word 296) g s)
    (back : s.regs 1 = link) (r10 : s.regs 10 = tag) (r11 : s.regs 11 = len)
    (r12 : s.regs 12 = cap) (r13 : s.regs 13 = list) (r14 : s.regs 14 = 1)
    (cell : Span (fun x => p.readable x ∧ I x) btcdRV64PrecomputedTags 8) :
    CheckedArrives p s fun u => On (saved tag len cap list link) cost u.mem ∧
      Enters btcdRV64MapAccess2FastStrBase (here + 90) sp g u.mem u ∧
      u.regs 10 = btcdRV64TagMapTypeBase ∧ u.regs 11 = readLE start btcdRV64PrecomputedTags 8 ∧
      u.regs 12 = tag ∧ u.regs 13 = len := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_open code b text run 296 128 back
  rv_step text run [r10]
  desk_put code b text 304 tag rfl
  rv_step text run [r14]
  desk_put code b text 336 1 rfl
  rv_step text run [r13]
  desk_put code b text 328 list rfl
  rv_step text run [r12]
  desk_put code b text 320 cap rfl
  rv_step text run [r11]
  desk_put code b text 312 len rfl
  rv_step text run [r10, r11]
  have cell' : here + (64#64 + (8306688 + -232)) = btcdRV64PrecomputedTags := by decide
  rw [cell']
  refine ⟨⟨by decide, cell.mono fun _ h => h.1⟩, ?_⟩
  refine from_pc (a := lookJump.1) (by dsimp only; decide) ?_
  refine look_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, rfl, run.thread⟩, rfl, rfl⟩,
    show here + 2431648#64 = btcdRV64TagMapTypeBase by decide,
    b.kept.frame.read (cell.mono fun _ h => h.2), rfl, rfl⟩

/-- The words at two places are the same. -/
theorem quad_congr {o : Nat} {v w : Nat → Word} (same : ∀ i, i < 4 → v i = w i) :
    quad o v = quad o w := by
  simp only [quad, same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide)]

/-- The branch after the lookup is taken if the low byte is not zero. -/
private theorem found_test {x : Word} : (x &&& 255 != 0) = true ↔ x.truncate 8 ≠ 0#8 := by
  bv_decide

/-- The second byte loop copies a hash from the offset 96 to the offset 64. -/
private theorem settle {base : Word} {r w : Nat → Word} {m : Memory}
    (b : On (quad 96 w ++ saved tag len cap list link) cost m)
    (code : Linked p I start (base, ByteLoop.fromLocal)) (r8 : r 8 = sp + word 96)
    (r7 : r 7 = sp + word 64) (r6 : r 6 = sp + word 128) (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨base, r, m⟩ fun u => Runs (base + 72) sp g u ∧
      (∀ k, k ≠ 5 → k ≠ 8 → k ≠ 7 → u.regs k = r k) ∧
      On (quad 64 w ++ saved tag len cap list link) cost u.mem := by
  refine CheckedArrives.next (b.loop (off := 64) (src := sp + word 96) code
    (ByteLoop.roundLocal code.1) r8 r7 (by rw [r6, BitVec.add_assoc]; rfl) stack thread
    (b.kept.frame.held.high b.kept.frame.held.read (show 96 + 32 ≤ 352 by decide))
    (b.kept.frame.clear (.inl (by decide)) (show 96 + 32 ≤ 352 by decide)
      (show 64 + 32 ≤ 352 by decide)) (of_decide_eq_true rfl) (.inl (by decide)))
    fun u ⟨run, keep, b'⟩ => ⟨u, .refl, run, keep, ?_⟩
  rw [quad_congr (quad_words fun f mem => b.kept.holds f (List.mem_append_left _ mem))] at b'
  exact b'.forget fun q mem => (List.mem_append.mp mem).elim (List.mem_append_left _)
    fun mem => List.mem_append_right _ (List.mem_append_right _ mem)

/-- The function copies the result of the lookup. -/
theorem copy (b : On (saved tag len cap list link) cost s.mem)
    (code : Linked p I start (here, btcdRV64TaggedHash)) (jump : Linked p I start singleJump)
    (run : Runs (here + 90) sp g s) (r10 : s.regs 10 = a)
    (value : Span (fun x => p.readable x ∧ I x) a 32) :
    CheckedArrives p s fun u =>
      On (quad 64 (words s.mem a) ++ saved tag len cap list link) cost u.mem ∧
      ((s.regs 11).truncate 8 ≠ 0#8 ∧ Runs (here + 434) sp g u ∨
        (s.regs 11).truncate 8 = 0#8 ∧ Enters btcdRV64Sha256Base (here + 270) sp g u.mem u ∧
          u.regs 10 = tag ∧ u.regs 11 = len ∧ u.regs 12 = cap) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have first_ := code.part (sub := ByteLoop.fromReply) 98 (by decide) (by decide)
    (by decide +kernel)
  have second := code.part (sub := ByteLoop.fromLocal) 180 (by decide) (by decide)
    (by decide +kernel)
  refine from_pc run.pc ?_
  rv_step text 98 run [r10]
  refine from_pc (a := here + word 98) rfl ?_
  refine CheckedArrives.next (b.loop (off := 96) (src := a) first_ (ByteLoop.roundReply first_.1)
    r10 rfl rfl run.stack run.thread (value.mono fun _ h => h.1)
    (b.kept.frame.apart (value.mono fun _ h => h.2) (show 96 + 32 ≤ 352 by decide))
    (of_decide_eq_true rfl) (.inl (by decide))) fun u ⟨run, keep, b⟩ => ?_
  have text := code.now b.kept.frame
  dsimp only at text keep b
  have u11 : u.regs 11 = s.regs 11 := keep 11 (by decide) (by decide) (by decide)
  refine from_pc (a := here + 170#64) (run.pc.trans (by decide)) ?_
  rv_step text 180 run []
  refine from_pc (a := here + word 180) rfl ?_
  refine CheckedArrives.next (settle b second rfl rfl rfl run.stack run.thread)
    fun v ⟨run, keep, b⟩ => ?_
  have text := code.now b.kept.frame
  dsimp only at text keep b
  have v11 : v.regs 11 = s.regs 11 := (keep 11 (by decide) (by decide) (by decide)).trans u11
  refine from_pc (a := here + 252#64) (run.pc.trans (by decide)) ?_
  rv_step text run [v11]
  by_cases none : (s.regs 11).truncate 8 = 0#8
  · rw [ite_eq_right (found_test.mp · none)]
    refine from_pc (a := here + 260#64) rfl ?_
    rv_step text run [slot% b 304 8 tag, slot% b 312 8 len, slot% b 320 8 cap]
    refine ⟨b.kept.load 304 (by decide) rfl, b.kept.load 312 (by decide) rfl,
      b.kept.load 320 (by decide) rfl, ?_⟩
    refine from_pc (a := singleJump.1) (by dsimp only; decide) ?_
    refine single_stub.hop jump b.kept.frame fun x => ?_
    exact ⟨_, .refl, b, .inr ⟨none, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
  rw [ite_eq_left (found_test.mpr none)]
  exact ⟨_, .refl, b, .inl ⟨none, ⟨by dsimp only; decide, run.stack, run.thread⟩⟩⟩

/-- The function copies the digest that it has computed. -/
theorem copied (b : On (saved tag len cap list link) cost s.mem)
    (code : Linked p I start (here, btcdRV64TaggedHash)) (run : Runs (here + 270) sp g s) :
    CheckedArrives p s fun u => Runs (here + 434) sp g u ∧
      On (quad 64 (words s.mem (sp + word 8)) ++ saved tag len cap list link) cost u.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have first_ := code.part (sub := ByteLoop.fromLocal) 280 (by decide) (by decide)
    (by decide +kernel)
  have second := code.part (sub := ByteLoop.fromLocal) 362 (by decide) (by decide)
    (by decide +kernel)
  refine from_pc run.pc ?_
  rv_step text 280 run []
  refine from_pc (a := here + word 280) rfl ?_
  refine CheckedArrives.next (b.loop (off := 96) (src := sp + word 8) first_
    (ByteLoop.roundLocal first_.1) rfl rfl (by rw [BitVec.add_assoc]; rfl) run.stack run.thread
    (b.kept.frame.held.high b.kept.frame.held.read (show 8 + 32 ≤ 352 by decide))
    (b.kept.frame.clear (.inr (by decide)) (show 8 + 32 ≤ 352 by decide)
      (show 96 + 32 ≤ 352 by decide)) (of_decide_eq_true rfl) (.inl (by decide)))
    fun u ⟨run, keep, b⟩ => ?_
  have text := code.now b.kept.frame
  dsimp only at text b
  refine from_pc (a := here + 352#64) (run.pc.trans (by decide)) ?_
  rv_step text 362 run []
  refine from_pc (a := here + word 362) rfl ?_
  exact CheckedArrives.next (settle b second rfl rfl rfl run.stack run.thread)
    fun v ⟨run, keep, b⟩ => ⟨v, .refl, ⟨run.pc.trans (by decide), run.stack, run.thread⟩, b⟩

/-- The function clears the SHA-256 state in its frame and calls Reset. -/
theorem clear {w : Nat → Word} (b : On (quad 64 w ++ saved tag len cap list link) cost s.mem)
    (code : Linked p I start (here, btcdRV64TaggedHash)) (jump : Linked p I start resetJump)
    (run : Runs (here + 434) sp g s) :
    CheckedArrives p s fun u =>
      On (state (fun _ => 0) ++ quad 64 w ++ saved tag len cap list link) cost u.mem ∧
      Enters btcdRV64ShaResetBase (here + 504) sp g u.mem u ∧ u.regs 10 = sp + word 152 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  desk_put code b text 152 0 rfl
  rv_step text run []
  desk_put code b text 160 0 rfl
  rv_step text run []
  desk_put code b text 168 0 rfl
  rv_step text run []
  desk_put code b text 176 0 rfl
  rv_step text run []
  desk_put code b text 184 0 rfl
  rv_step text run []
  desk_put code b text 192 0 rfl
  rv_step text run []
  desk_put code b text 200 0 rfl
  rv_step text run []
  desk_put code b text 208 0 rfl
  rv_step text run []
  desk_put code b text 216 0 rfl
  rv_step text run []
  desk_put code b text 224 0 rfl
  rv_step text run []
  desk_put code b text 232 0 rfl
  rv_step text run []
  desk_put code b text 240 0 rfl
  rv_step text run []
  desk_put code b text 248 0 rfl
  rv_step text run []
  desk_put code b text 256 0 rfl
  rv_step text run []
  desk_put code b text 264 0 rfl
  rv_step text run []
  desk_forget b (state (fun _ => 0) ++ quad 64 w ++ saved tag len cap list link)
  refine from_pc (a := resetJump.1) (by dsimp only; decide) ?_
  refine reset_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.TagHash
