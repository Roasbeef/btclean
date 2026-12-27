import BtcLean.Impl.ISA.Core.Bip143.Copy
import BtcLean.Impl.ISA.X86.GoNested
import BtcLean.Impl.ISA.X86.GoParts
import BtcLean.Impl.ISA.X86.ShaCalls
import BtcLean.Impl.ISA.X86.ShaResetRun
import BtcLean.Impl.ISA.X86.TagHashCode

/-!
  # The SHA-256 state in the frame of TaggedHash on x86-64

  The compiler keeps the SHA-256 state of TaggedHash in the frame of the
  function. The methods of the state get its address.

  Checked claims:
  * A block that does not store to the state keeps its message.
  * Reset starts with the empty message, and Write appends a slice.
-/

namespace BtcLean.Impl.ISA.X86.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g a ret src base : Word}
  {depth e fee cost n : Nat} {I : Word → Prop} {start first m heap : Memory} {l : Fields}
  {u : State} {msg input : List UInt8} {post : State → Prop}

/-- An object in the frame of a routine lies outside the lower part of the
frame. -/
theorem inner {top off cut : Nat} (f : GoFrame p H ⟨sp, depth, top⟩ g I start m) (away : cut ≤ off)
    (fits : off + n ≤ top) : GoOwned p H ⟨sp, depth, cut⟩ I (sp + word off) n m := by
  have low := f.held.deep
  have high := (f.held.base f.held.write).1
  dsimp only at low high
  have slot := f.slot fits
  refine ⟨f.held.high f.held.read fits, f.held.high f.held.write fits, slot,
    ⟨slot.1, fun i hi => ?_⟩, f.spare fits⟩
  unfold StackArea.Off
  dsimp only
  rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The words of the state are known words. -/
theorem peeked (h : Kept p H layout sp g depth I start first l cost m) :
    Kept p H layout sp g depth I start first
      (state (fun i => readLE m (sp + word (144 + 8 * i)) 8) ++ l) cost m :=
  ((((((((((((((h.peek 256 (by decide)).peek 248 (by decide)).peek 240 (by decide)).peek 232
    (by decide)).peek 224 (by decide)).peek 216 (by decide)).peek 208 (by decide)).peek 200
    (by decide)).peek 192 (by decide)).peek 184 (by decide)).peek 176 (by decide)).peek 168
    (by decide)).peek 160 (by decide)).peek 152 (by decide)).peek 144 (by decide)

/-- Two offsets in a row. -/
private theorem shift (x : Word) (i j : Nat) : x + word i + word j = x + word (i + j) := by
  rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]

/-- Each word of the state is in the list. -/
private theorem state_get (v : Nat → Word) {i : Nat} (small : i < 15) :
    (144 + 8 * i, 8, v i) ∈ state v := by
  interval_cases i <;> simp

/-- The state has the same message while its words are the same. -/
theorem stream_kept (h : Kept p H layout sp g depth I start first
      (state (fun i => readLE m (sp + word (144 + 8 * i)) 8) ++ l) cost heap)
    (stream : ShaStream.At m (sp + word 144) msg) : ShaStream.At heap (sp + word 144) msg := by
  refine GoSink.stream_same stream (words_copied (n := 15) fun i lt => ?_)
  have at_ := h.holds _ (List.mem_append_left _ (state_get _ lt))
  rw [shift]
  exact at_

/-- The frame holds a copy of the 32 bytes at `a`. -/
theorem copy_eq (h : Kept p H layout sp g depth I start first (hashed m a ++ l) cost heap) :
    ShaReply.argument heap (sp + word 56) 32 = ShaReply.argument m a 32 := by
  refine Core.Bip143.argument_words (h.holds (56, 8, _) (by field_mem)) ?_ ?_ ?_
  · exact (congrArg (readLE heap · 8) (shift sp 56 8)).trans (h.holds (64, 8, _) (by field_mem))
  · exact (congrArg (readLE heap · 8) (shift sp 56 16)).trans (h.holds (72, 8, _) (by field_mem))
  exact (congrArg (readLE heap · 8) (shift sp 56 24)).trans (h.holds (80, 8, _) (by field_mem))

/-- The state as an object of a callee. -/
theorem lend (h : Kept p H layout sp g depth I start first l cost m)
    (at_ : Enters base ret sp g m u) (deep : 8 + e ≤ depth)
    (stream : ShaStream.At m (sp + word 144) msg) :
    GoSink p H ⟨u.regs 4, e, 40⟩ I (sp + word 144) msg u.mem where
  toGoOwned := h.part at_ deep (by decide) (by decide)
  aligned := by
    have even := h.frame.aligned
    have top := (h.frame.held.base h.frame.held.write).1
    dsimp only at even top
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  stream := GoSink.stream_same stream fun i hi =>
    (at_.hidden h.frame (by omega)).kept _
      ((h.frame.slot (off := 144) (k := 120) (show 144 + 120 ≤ 352 by decide)).2 i hi) nofun

/-- The function calls Write with a slice. -/
theorem write (calls : ShaCalls p lib H e fee)
    (h : Kept p H layout sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64ShaWriteBase ret sp g m u)
    (text : Linked p I start (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite)) (deep : 8 + e ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (stream : ShaStream.At m (sp + word 144) msg)
    (short : msg.length + input.length < 2 ^ 61) (ptr : u.regs 0 = sp + word 144)
    (size : u.regs 1 = word input.length) (room : input.length ≤ (u.regs 7).toNat)
    (source : Source p H ⟨u.regs 4, e, 40⟩ u.mem (u.regs 3) input.length)
    (clear : DisjointRead (sp + word 144) 120 (u.regs 3) input.length)
    (bytes : ShaReply.argument u.mem (u.regs 3) (word input.length) = input)
    (avoid : Avoid l [(0, 32), (144, 120)] layout.top)
    (next : ∀ t, Runs ret sp g t → Kept p H layout sp g depth I start first l cost t.mem →
      ShaStream.At t.mem (sp + word 144) (msg ++ input) → Served p lib post t) :
    Served p lib post u := by
  refine (calls.write I start msg input u (at_.enter h.frame text deep (by decide) canonical)
    (by rw [ptr]; exact lend h at_ deep stream) short size room source
    (by rw [ptr]; exact .single clear) (by rw [size]; exact bytes)).run
    fun t ⟨back, stream, effect⟩ => ?_
  rw [ptr] at stream effect
  refine next t (at_.back back) ?_ stream
  have k := h.visited at_ (by omega) effect (rs := [(0, 32), (144, 120)]) (fun w mem => by
    rw [at_.up] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨_, .tail _ (.head _), rfl⟩
    exact ⟨_, .head _, congrArg (·, 32) (BitVec.add_zero sp).symm⟩) avoid (by decide)
  exact k

/-- The function calls Reset for its cleared state. -/
theorem reset (h : Kept p H layout sp g depth I start first (state (fun _ => 0) ++ l) cost m)
    (at_ : Enters btcdAMD64ShaResetBase ret sp g m u) (user : Canonical p)
    (text : Linked p I start (btcdAMD64ShaResetBase, btcdAMD64ShaReset)) (deep : 8 ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (ptr : u.regs 0 = sp + word 144)
    (avoid : Avoid l [(144, 120)] layout.top)
    (next : ∀ t, Runs ret sp g t → Kept p H layout sp g depth I start first l cost t.mem →
      ShaStream.At t.mem (sp + word 144) [] → Served p lib post t) :
    Served p lib post u := by
  have k := h.entered at_ deep
  have cut : 56 ≤ layout.top := by decide
  have own := inner k.frame (off := 144) (n := 120) (cut := 56) (by decide) (by decide)
  have zero : ∀ i < 8 * 15, u.mem (sp + word 144 + word i) = 0 :=
    words_copied (heap := u.mem) (m := fun _ => 0) (b := 0) fun i lt => by
      have at_ := k.holds _ (List.mem_append_left _ (state_get _ lt))
      rw [shift]
      exact Eq.trans at_ (read_zero fun _ _ => rfl).symm
  refine .block (ShaReset.run text user (.of at_ canonical) (k.frame.enter le_rfl cut) deep ptr own
    zero) fun t ⟨run, writes, stream⟩ => next t run ?_ stream
  refine (k.forget fun q mem => List.mem_append_right _ mem).wrote (k := 0) (rs := [(144, 120)])
    writes (Nat.zero_le _) (fun w mem => ?_) avoid (by decide)
  exact .inr ⟨_, .head _, by obtain rfl := List.mem_singleton.mp mem; exact .refl _⟩

end BtcLean.Impl.ISA.X86.TagHash
