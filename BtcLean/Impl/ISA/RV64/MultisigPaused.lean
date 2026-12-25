import BtcLean.Impl.ISA.FrameWords
import BtcLean.Impl.ISA.RV64.MultisigFrame
import BtcLean.Impl.ISA.RV64.MultisigSeat

/-!
  # btcd's RV64 opcodeCheckMultiSig between two of its steps

  Between two steps the opcode knows its inputs, some words of its frame, the
  depth of the main stack and the number of operations. The frame has 600
  bytes, and 48 bytes of the caller follow.

  Checked claims:
  * Stores to the frame and calls keep these facts.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Segwit (Fields puts look covers puts_changes)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The facts between two steps. The main stack has `d` items, the frame holds
the words of the list, and at most `cost` was taken from the heap. -/
structure Paused (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start : Memory) (d ops cost : Nat) (l : List (Nat × Word)) (m : Memory) :
    Prop where
  /-- The inputs have their first values. -/
  frame : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start m
  /-- The words of the frame. -/
  words : FrameWords m sp l
  /-- The depth of the main stack. -/
  items : readLE m (c.vm + 296) 8 = word d
  /-- The number of operations. -/
  count : readLE m (c.vm + 376) 8 = word ops
  /-- What was taken from the heap. -/
  grown : H.Grown cost start m
  /-- A runtime call leaves the engine alone. -/
  engine : Span (H.Safe sp m) c.vm 440

variable {p : Permissions} {H : GoHeap} {S V : Service} {I : Word → Prop} {sp : Word}
  {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e i d ops cost more n : Nat}
  {flags : Script.Flags} {script : List UInt8} {start m heap : Memory} {l q : List (Nat × Word)}
  {st : Fields} {rs : List (Word × Nat)}

/-- A small number as a signed word. -/
theorem word_int (small : n < 2 ^ 63) : (word n).toInt = n := by
  rw [word, BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega

/-- A small number as a word. -/
theorem word_nat (small : n < 2 ^ 64) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- The next number. -/
theorem word_succ (n : Nat) : word n + 1 = word (n + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

/-- The opcode may use its frame, and its code is loaded. -/
theorem Base.seat (env : Base p I c start)
    (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) : Seat p sp c.vm m where
  image := (env.text _ (.head _)).now f
  run := (env.text _ (.head _)).1
  read := f.held.base f.held.read
  write := f.held.base f.held.write
  align := f.aligned
  engine := env.engine.1
  lined := env.engine.2.2
  apart := by simpa [word] using f.held.apart (off := 0) (n := 648) frame.engine le_rfl

/-- The two written words of the engine lie outside the frame. -/
theorem Frame.off_frame (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start m) {off k : Nat} (fits : off + n ≤ 648)
    (inner : k + 8 ≤ 440) : DisjointRead (sp + word off) n (c.vm + BitVec.ofNat 64 k) 8 :=
  (f.held.apart (off := off) (n := n) frame.engine fits).field k 8 inner

/-- A stretch that spares the inputs, the known words and the two counters. -/
theorem Paused.spent (h : Paused p H I sp depth c start d ops cost l m)
    (s : GoSpent H sp rs more m heap) (spare : ∀ x, I x → Outside rs x)
    (words : FrameWords heap sp q) {d' ops' : Nat}
    (items : readLE heap (c.vm + 296) 8 = word d')
    (count : readLE heap (c.vm + 376) 8 = word ops') :
    Paused p H I sp depth c start d' ops' (cost + more) q heap where
  frame := GoSpent.frame (a := ⟨sp, depth, 648⟩) s h.frame spare
  words := words
  items := items
  count := count
  grown := h.grown.trans s.grown
  engine := h.engine.mono fun _ safe => safe.grown s.grown

/-- No input lies in the frame. -/
theorem Paused.inputs_off (h : Paused p H I sp depth c start d ops cost l m) {off : Nat}
    (fits : off + n ≤ 648) {x : Word} (mem : I x) : n ≤ (x - (sp + word off)).toNat :=
  h.frame.held.off_high (h.frame.off x mem) fits

/-- Stores to the frame change only the known words. -/
theorem Paused.puts (h : Paused p H I sp depth c start d ops cost l m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (mem : heap = Segwit.puts m sp st)
    (cover : covers [(0, n)] st = true) (fits : n ≤ 648)
    (next : q.map (fun r => look r.1 st (l.lookup r.1)) = q.map (fun r => some r.2)) :
    Paused p H I sp depth c start d ops cost q heap ∧
      GoSpent H sp [(sp + word 0, n)] 0 m heap := by
  subst mem
  have writes : Changes [(sp + word 0, n)] m (Segwit.puts m sp st) := puts_changes cover
  have wide : 0 + n ≤ 648 := by omega
  have s : GoSpent H sp [(sp + word 0, n)] 0 m (Segwit.puts m sp st) :=
    GoSpent.slots h.frame writes wide (.head _)
  have keep {k : Nat} (inner : k + 8 ≤ 440) :
      readLE (Segwit.puts m sp st) (c.vm + BitVec.ofNat 64 k) 8 =
        readLE m (c.vm + BitVec.ofNat 64 k) 8 :=
    writes.read (.single (frame.off_frame h.frame wide inner))
  have spare : ∀ x, I x → Outside [(sp + word 0, n)] x := fun x mem r one => by
    obtain rfl := List.mem_singleton.mp one
    exact h.inputs_off wide mem
  have done := h.spent s spare (h.words.puts next)
    ((keep (k := 296) (by decide)).trans h.items) ((keep (k := 376) (by decide)).trans h.count)
  rw [Nat.add_zero] at done
  exact ⟨done, s⟩

/-- A call that changes its argument slots and other ranges. The ranges hold
neither inputs nor the two counters. -/
theorem Paused.call (h : Paused p H I sp depth c start d ops cost l m)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (s : GoSpent H sp ((sp + word 8, n) :: rs) more m heap)
    (inner : FrameWords.Inner l (8 + n) 648 = true) (fits : 8 + n ≤ 648)
    (far : ∀ r ∈ rs, DisjointRead r.1 r.2 sp 648) (free : ∀ x, I x → Outside rs x)
    (off : ∀ r ∈ rs, DisjointRead r.1 r.2 c.vm 440) :
    Paused p H I sp depth c start d ops (cost + more) l heap := by
  have keep {k : Nat} (inner : k + 8 ≤ 440) :
      readLE heap (c.vm + BitVec.ofNat 64 k) 8 = readLE m (c.vm + BitVec.ofNat 64 k) 8 := by
    refine s.read (h.engine.field k 8 inner) fun r one => ?_
    rcases List.mem_cons.mp one with rfl | one
    · exact frame.off_frame h.frame fits inner
    exact (off r one).field k 8 inner
  have words := FrameWords.call (a := ⟨sp, depth, 648⟩) h.words h.frame s inner
    ⟨by change 648 ≤ _; omega, by omega⟩ far
  refine h.spent s (fun x mem r one => ?_) words ((keep (k := 296) (by decide)).trans h.items)
    ((keep (k := 376) (by decide)).trans h.count)
  rcases List.mem_cons.mp one with rfl | one
  · exact h.inputs_off fits mem
  exact free x mem r one

/-- A call that may change the depth of the main stack. -/
theorem Paused.popCall (h : Paused p H I sp depth c start d ops cost l m)
    (env : Base p I c start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (s : GoSpent H sp ((sp + word 8, n) :: [(c.vm + 296, 8)]) more m heap)
    (inner : FrameWords.Inner l (8 + n) 648 = true) (fits : 8 + n ≤ 648)
    {d' : Nat}
    (items : readLE heap (c.vm + 296) 8 = word d') :
    Paused p H I sp depth c start d' ops (cost + more) l heap := by
  have spare : ∀ x, I x → Outside [(sp + word 8, n), (c.vm + 296, 8)] x := fun x mem r one => by
    rcases List.mem_cons.mp one with rfl | one
    · exact h.inputs_off fits mem
    obtain rfl := List.mem_singleton.mp one
    exact env.gap x mem _ (.head _)
  have words := FrameWords.call (a := ⟨sp, depth, 648⟩) h.words h.frame s inner
    ⟨by change 648 ≤ _; omega, by omega⟩ fun r one => by
    obtain rfl := List.mem_singleton.mp one
    have := frame.off_frame h.frame (off := 0) (n := 648) (k := 296) (by decide) (by decide)
    simpa [word] using this.flip
  have clear : Clear [(sp + word 8, n), (c.vm + 296, 8)] (c.vm + 376) 8 := fun r one => by
    rcases List.mem_cons.mp one with rfl | one
    · exact frame.off_frame h.frame fits (k := 376) (by decide)
    obtain rfl := List.mem_singleton.mp one
    exact Segwit.gap_disjoint (b := 296) (k := 8) (by decide) (by decide) (by decide)
  have count := (s.read (h.engine.field 376 8 (by decide)) clear).trans h.count
  exact h.spent s spare words items count

/-- One more or one fewer item on the main stack. -/
theorem Paused.pop (h : Paused p H I sp depth c start d ops cost l m)
    (env : Base p I c start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (s : GoSpent H sp ((sp + word 8, n) :: [(c.vm + 296, 8)]) 0 m heap)
    (inner : FrameWords.Inner l (8 + n) 648 = true) (fits : 8 + n ≤ 648)
    {d' : Nat}
    (items : readLE heap (c.vm + 296) 8 = word d') :
    Paused p H I sp depth c start d' ops cost l heap := by
  have done := h.popCall env frame s inner fits items
  rwa [Nat.add_zero] at done

/-- A higher bound on the heap use also holds. -/
theorem Paused.raise (h : Paused p H I sp depth c start d ops cost l m) (le : cost ≤ more) :
    Paused p H I sp depth c start d ops more l m :=
  { h with grown := ⟨h.grown.live, by have := h.grown.room; omega⟩ }

/-- The opcode counts the keys as operations. -/
theorem Paused.counted (h : Paused p H I sp depth c start d ops cost l m)
    (env : Base p I c start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (inner : FrameWords.Inner l 8 648 = true) {ops' : Nat} :
    Paused p H I sp depth c start d ops' cost l (storeLE 8 m (c.vm + 376) (word ops')) := by
  have writes : Changes [(c.vm + 376, 8)] m (storeLE 8 m (c.vm + 376) (word ops')) :=
    .store (off := 0) (width := 8) (.head _) (by decide) (by simp) _ _
  have s : GoSpent H sp ((sp + word 8, 0) :: [(c.vm + 376, 8)]) 0 m
      (storeLE 8 m (c.vm + 376) (word ops')) := by
    refine .plain (fun x mine => writes x fun r one => ?_) fun x _ off => writes x fun r one =>
      off r (.tail _ one)
    obtain rfl := List.mem_singleton.mp one
    exact frame.free x mine _ (.tail _ (.head _))
  have spare : ∀ x, I x → Outside [(sp + word 8, 0), (c.vm + 376, 8)] x := fun x mem r one => by
    rcases List.mem_cons.mp one with rfl | one
    · exact Nat.zero_le _
    obtain rfl := List.mem_singleton.mp one
    exact env.gap x mem _ (.tail _ (.head _))
  have words := FrameWords.call (a := ⟨sp, depth, 648⟩) h.words h.frame s inner
    ⟨by change 648 ≤ _; omega, by omega⟩ fun r one => by
    obtain rfl := List.mem_singleton.mp one
    have := frame.off_frame h.frame (off := 0) (n := 648) (k := 376) (by decide) (by decide)
    simpa [word] using this.flip
  have items := (writes.read (.single (Segwit.gap_disjoint (sp := c.vm) (b := 376) (k := 8)
    (c := 296) (n := 8) (by decide) (by decide) (by decide)))).trans h.items
  have done := h.spent s spare words items (Scan.read_eight _ _ _)
  rwa [Nat.add_zero] at done

end BtcLean.Impl.ISA.RV64.Multisig
