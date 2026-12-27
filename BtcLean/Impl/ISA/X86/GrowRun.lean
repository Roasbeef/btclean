import BtcLean.Impl.ISA.HeldBuffer
import BtcLean.Impl.ISA.X86.GrowCode
import BtcLean.Impl.ISA.X86.GrowSliceRun

/-!
  # The run of the method grow of bytes.Buffer on x86-64

  Checked claims:
  * Every run gives the buffer a new slice with the old bytes at its start and
    with room for the new bytes. The method returns the index of the first new
    byte.
-/

namespace BtcLean.Impl.ISA.X86.BufferGrow

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {o ptr cap : Word}
  {depth d n top fee : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- What the method leaves behind: the buffer has a new slice of `new` bytes, and
its length already covers the next `n` bytes. -/
def Grown (p : Permissions) (H : GoHeap) (o : Word) (msg : List UInt8) (n : Nat) (m heap : Memory) :
    Prop :=
  ∃ (ptr : Word) (new : Nat), New p H ptr new m heap ∧
    Holds heap o (header ptr (msg.length + n) new) ∧ msg.length + n ≤ new ∧ new < 2 ^ 62 ∧
    Stored ptr msg heap

/-- The bytes that a call would read are stored there. -/
theorem stored_of {a : Word} {m : Memory} (small : msg.length < 2 ^ 64)
    (same : ShaReply.argument m a (word msg.length) = msg) : Stored a msg m := by
  intro i hi
  have width : (word msg.length).toNat = msg.length := Nat.mod_eq_of_lt small
  have at_ : (ShaReply.argument m a (word msg.length))[i]'(by rw [same]; exact hi) = msg[i] := by
    simp only [same]
  rw [← at_]
  simp [ShaReply.argument]

/-- The bytes of the message are stored at the start of the slice. -/
theorem stored {a : StackArea} {m : Memory} (h : HeldBuffer p H a I o ptr cap msg m) :
    Stored ptr msg m :=
  stored_of (by have := h.holds.fits; have := h.holds.small; omega) h.holds.bytes

/-- Every run gives the buffer a slice with room for the new bytes. -/
theorem grow_run (enter : GoEnter p H depth 24 here btcdAMD64BufferGrow I start s)
    (needs : Needs p lib H d I start) (deep : 240 + d ≤ depth) (r0 : s.regs 0 = o)
    (r3 : s.regs 3 = word n) (held : HeldBuffer p H ⟨s.regs 4, depth, 24⟩ I o ptr cap msg s.mem)
    (short : cap.toNat < msg.length + n) (most : msg.length + n ≤ top) (small : top < 2 ^ 58)
    (price : ∀ k ≤ rounded (2 * top), H.charge k ≤ fee) (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = word msg.length ∧ Grown p H o msg n s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(o, 40), (s.regs 4 + 8, 16)] fee s.mem t.mem) s := by
  have code := needs.texts (here, btcdAMD64BufferGrow) (by simp [texts])
  have user := needs.user
  have fits := held.holds.fits
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := 192 + d) (rs := [(o, 40)])
    enter (show 48 + (192 + d) ≤ depth by omega) (by decide)
  have own := held.head.callee (k := 48) (d := 192 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have data := held.data.callee (k := 48) (d := 192 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have b : Handles p H layout [(o, 40)] (s.regs 4 - word layout.frame) (s.regs 14) (192 + d) I start
      s.mem [(48, 8, readLE s.mem (s.regs 4) 8)] 0 o 40 (header ptr msg.length cap.toNat) s.mem :=
    { stage := b
      own := own
      mine := .head _
      holds := by
        have same : word cap.toNat = cap := by simp [word]
        simpa [header, Holds, word, same] using
          And.intro held.holds.base ⟨held.holds.size, held.holds.room, held.holds.unread⟩
      inside := by simp [header] }
  have least : H.charge 64 ≤ fee := price 64 (by unfold rounded; omega)
  refine Served.block (opens b code user run r0 r3) fun u ⟨run, b, u0, u3, u2⟩ => ?_
  refine Served.block (misses b code user run u0 u3 u2 fits short (by omega) (by omega))
    fun u ⟨mem, run, u0, u3, u1, u2, u8⟩ => ?_
  rw [← mem] at b
  refine Served.block (picks b code user (by omega) run u0 u3 u1 u2 u8 (by omega))
    fun u ⟨m, b, next⟩ => ?_
  rcases next with ⟨none, low, at_, a0, a3, a1⟩ | ⟨run, mem, u0, u3, u1, u2, u8, u6⟩
  · -- The first slice has 64 bytes.
    obtain rfl := held.empty none
    refine b.stage.kept.slice (k := .byte) needs.slices at_
      (needs.texts _ (by simp [texts])) (by omega) (by decide) needs.byte a0 a3 a1 low (by decide)
      (by
        have := b.stage.effect.grown.room
        exact (Nat.zero_add _).trans_le (least.trans (by omega)))
      (of_decide_eq_true rfl) (by decide) fun t run k own fresh => ?_
    have own := own.after (k.rebase).effect.grown
    refine Served.block (starts ((b.turn k).rebase.forget (fun _ m => m) (by simp [header])) code
      user needs.barrier needs.off run rfl) fun u ⟨run, b2⟩ => ?_
    refine Served.block (returns b2 code user enter.canonical run) fun u ⟨run, b2, u0⟩ => .done ?_
    have ⟨back, effect⟩ := close ((b.turn k).join b2).stage run
    have total := New.of_owned (own.after b2.stage.effect.grown) (fresh.toNew.before
      b.stage.effect.grown).free
    exact ⟨back, u0, ⟨t.regs 0, 64, total, b2.holds, by simpa using low, by decide,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      effect.weaken (by simpa [GoElement.width] using least)⟩
  -- The slice grows to at least twice its capacity.
  rw [← mem] at b
  refine Served.block (asks b code user (by omega) run u0 u3 u1 u2 u8 u6 fits short (by omega)
    (by omega)) fun u ⟨m, b, at_, u0, u3, u1, u7⟩ => ?_
  have source :
      Source p H ⟨s.regs 4 - word layout.frame, 192 + d, layout.top⟩ s.mem ptr msg.length := by
    simpa [word, StackArea.callee] using (Source.owned data).part 0 msg.length (by omega)
  have size : max (msg.length + n) (2 * cap.toNat) ≤ 2 * top := by omega
  have clear : Clear [(o, 40)] ptr msg.length := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact fun i hi => held.apart i (by omega)
  have now := b.stage.source source
  have bytes : Stored ptr msg m := fun i hi =>
    (b.stage.same source clear i hi).trans (stored held i hi)
  refine (GrowSlice.growSlice_run (d := d) (n := n) (cap := cap.toNat) (msg := msg) (src := ptr)
    (at_.enter b.stage.kept.frame (needs.texts _ (by simp [texts])) (d := 184 + d) (by omega)
      (by decide) (by decide)) needs le_rfl u0 u3 u1 u7 rfl (by omega) (by omega)
    (fun k le => price k (le.trans (by unfold rounded; omega))) (by
      have := (b.stage.effect.grown.trans (at_.hidden b.stage.kept.frame (by omega)).grown).room
      omega) (b.stage.kept.passes at_ (by omega) (by decide) now)
    (b.stage.kept.bytes at_ (by omega) now bytes)).bind
    fun t ⟨back, t3, new, t1, least, high, fresh, copy, effect⟩ => ?_
  have some' : 8 ≤ 192 + d := by omega
  have own := fresh.owned (at_.frame b.stage.kept.frame some')
  have ⟨e, stage⟩ := b.stage.visit (qs := []) (n := 32) at_ some' effect nofun nofun
    (of_decide_eq_true rfl) (by decide)
  have away : Clear [(o, 40)] (t.regs 0) msg.length := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    have past := at_.hidden b.stage.kept.frame some'
    exact fun i hi => (b.own.miss (fresh.before past.grown).free).flip i (by omega)
  have b3 : Handles p H layout [(o, 40)] (s.regs 4 - word layout.frame) (s.regs 14) (192 + d) I
      start t.mem _ 0 o 40 [] t.mem :=
    { stage := stage.rebase
      own := b.own.after e.grown
      mine := .head _
      holds := nofun
      inside := nofun }
  have wide : new < 2 ^ 62 := by
    unfold rounded at high
    omega
  refine Served.block (installs b3 code user needs.barrier needs.off (at_.back back) rfl t3 t1)
    fun u ⟨run, b3, u2⟩ => ?_
  refine Served.block (fills b3 code user enter.canonical run u2 (by omega) (by omega))
    fun u ⟨run, b3, u0⟩ => .done ?_
  have ⟨back, effect⟩ := close (stage.join b3.stage) run
  have source : Source p H ⟨s.regs 4 - word layout.frame, 192 + d, layout.top⟩ t.mem (t.regs 0)
      msg.length := by simpa [word] using (Source.owned own).part 0 msg.length (by omega)
  have past := b.stage.effect.grown.trans (at_.hidden b.stage.kept.frame some').grown
  exact ⟨back, u0, ⟨t.regs 0, new, .of_owned (own.after b3.stage.effect.grown)
    (fresh.before past).free, b3.holds, by omega, wide,
    fun i hi => (b3.stage.same source away i hi).trans (copy i hi)⟩, effect.weaken (by omega)⟩

end BtcLean.Impl.ISA.X86.BufferGrow
