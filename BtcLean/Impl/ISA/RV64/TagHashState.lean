import BtcLean.Impl.ISA.FrameObject
import BtcLean.Impl.ISA.RV64.ShaCalls
import BtcLean.Impl.ISA.RV64.ShaResetRun
import BtcLean.Impl.ISA.RV64.TagHashFeed
import BtcLean.Impl.ISA.X86.GoPairs

/-!
  # The SHA-256 state in the frame of TaggedHash on RV64

  The compiler keeps the SHA-256 state of TaggedHash in the frame of the
  function. The methods of the state get its address.

  Checked claims:
  * A block that does not store to the state keeps its message.
  * Reset starts with the empty message, and Write appends a slice.
-/

namespace BtcLean.Impl.ISA.RV64.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (argument_words quad quad_words words)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (read_zero words_copied)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a ret base : Word}
  {depth e fee cost : Nat} {I : Word → Prop} {start first m heap : Memory} {l : Fields}
  {u : State} {msg input : List UInt8} {post : State → Prop}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- The words of the state are known words. -/
theorem peeked (b : On l cost m) :
    On (state (fun i => readLE m (sp + word (152 + 8 * i)) 8) ++ l) cost m :=
  ((((((((((((((b.peek 264 (by decide)).peek 256 (by decide)).peek 248 (by decide)).peek 240
    (by decide)).peek 232 (by decide)).peek 224 (by decide)).peek 216 (by decide)).peek 208
    (by decide)).peek 200 (by decide)).peek 192 (by decide)).peek 184 (by decide)).peek 176
    (by decide)).peek 168 (by decide)).peek 160 (by decide)).peek 152 (by decide)

/-- Two offsets in a row. -/
private theorem shift (x : Word) (i j : Nat) : x + word i + word j = x + word (i + j) := by
  rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]

/-- Each word of the state is in the list. -/
private theorem state_get (v : Nat → Word) {i : Nat} (small : i < 15) :
    (152 + 8 * i, 8, v i) ∈ state v := by
  interval_cases i <;> simp

/-- The state has the same message while its words are the same. -/
theorem stream_kept (b : On (state (fun i => readLE m (sp + word (152 + 8 * i)) 8) ++ l) cost heap)
    (stream : ShaStream.At m (sp + word 152) msg) : ShaStream.At heap (sp + word 152) msg := by
  refine GoSink.stream_same stream (words_copied (n := 15) fun i lt => ?_)
  have at_ := b.kept.holds _ (List.mem_append_left _ (state_get _ lt))
  rw [shift]
  exact at_

/-- The frame holds a copy of the 32 bytes at `a`. -/
theorem copy_eq (b : On (quad 64 (words m a) ++ l) cost heap) :
    ShaReply.argument heap (sp + word 64) 32 = ShaReply.argument m a 32 :=
  argument_words (quad_words fun f mem => b.kept.holds f (List.mem_append_left _ mem))

/-- The state is aligned. -/
theorem aligned (b : On l cost m) : (sp + word 152).toNat % 8 = 0 :=
  b.kept.lined 152 8 (by decide) rfl (by decide) (by decide)

/-- The state as an object of a callee. -/
theorem lend (b : On l cost m) (deep : e ≤ depth) (stream : ShaStream.At m (sp + word 152) msg) :
    GoSink p H ⟨sp, e, 40⟩ I (sp + word 152) msg m where
  toGoOwned := (b.kept.frame.enter deep le_rfl).object (by decide)
    (show 152 + 120 ≤ 352 by decide)
  aligned := aligned b
  stream := stream

/-- The function calls Write with a slice. -/
theorem write (calls : ShaCalls p lib H e fee) (b : On l cost u.mem)
    (at_ : Enters btcdRV64ShaWriteBase ret sp g u.mem u)
    (text : Linked p I start (btcdRV64ShaWriteBase, btcdRV64ShaWrite)) (deep : e ≤ depth)
    (even : ret &&& ~~~1 = ret) (stream : ShaStream.At u.mem (sp + word 152) msg)
    (short : msg.length + input.length < 2 ^ 61) (ptr : u.regs 10 = sp + word 152)
    (size : u.regs 12 = word input.length) (room : input.length ≤ (u.regs 13).toNat)
    (legal : (u.regs 13).toNat < 2 ^ 63)
    (source : Source p H ⟨sp, e, 40⟩ u.mem (u.regs 11) input.length)
    (clear : DisjointRead (sp + word 152) 120 (u.regs 11) input.length)
    (bytes : ShaReply.argument u.mem (u.regs 11) (word input.length) = input)
    (avoid : Avoid l [(152, 120), (8, 32)] layout.top)
    (next : ∀ t, Runs ret sp g t → On l cost t.mem →
      ShaStream.At t.mem (sp + word 152) (msg ++ input) → Served p lib post t) :
    Served p lib post u := by
  refine (calls.write I start msg input u (at_.enter b.kept.frame text deep (by decide) even)
    (by rw [at_.run.stack, ptr]; exact lend b deep stream) short size room legal
    (by rw [at_.run.stack]; exact source) (by rw [ptr]; exact .single clear)
    (by rw [size]; exact bytes)).run fun t ⟨back, stream, effect⟩ => ?_
  rw [ptr] at stream effect
  rw [at_.run.stack] at effect
  exact next t (at_.back back) (b.visit (parts := [(152, 120), (8, 32)]) effect avoid
    (by decide)) stream

/-- The function calls Reset for its cleared state. -/
theorem reset (b : On (state (fun _ => 0) ++ l) cost u.mem)
    (at_ : Enters btcdRV64ShaResetBase ret sp g u.mem u)
    (text : Linked p I start (btcdRV64ShaResetBase, btcdRV64ShaReset))
    (even : ret &&& ~~~1 = ret) (ptr : u.regs 10 = sp + word 152)
    (avoid : Avoid l [(152, 120)] layout.top)
    (next : ∀ t, Runs ret sp g t → On l cost t.mem → ShaStream.At t.mem (sp + word 152) [] →
      Served p lib post t) : Served p lib post u := by
  have zero : ∀ i < 8 * 15, u.mem (sp + word 152 + word i) = 0 :=
    words_copied (heap := u.mem) (m := fun _ => 0) (b := 0) fun i lt => by
      have at_ := b.kept.holds _ (List.mem_append_left _ (state_get _ lt))
      rw [shift]
      exact Eq.trans at_ (read_zero fun _ _ => rfl).symm
  have f := b.kept.frame
  refine .block (ShaReset.run (text.now f) text.1 at_.run.pc ptr
    (f.held.high f.held.read (show 152 + 120 ≤ 352 by decide))
    (f.held.high f.held.write (show 152 + 120 ≤ 352 by decide))
    (aligned b) (by rw [at_.link]; exact even) zero)
    fun t ⟨pc, stack, thread, writes, stream⟩ => next t (at_.back ⟨pc, stack, thread⟩) ?_ stream
  exact (b.forget fun q mem => List.mem_append_right _ mem).visit (parts := [(152, 120)])
    (f.own (show 152 + 120 ≤ 352 by decide) ⟨_, .head _, .refl _⟩ writes) avoid (by decide)

end BtcLean.Impl.ISA.RV64.TagHash
