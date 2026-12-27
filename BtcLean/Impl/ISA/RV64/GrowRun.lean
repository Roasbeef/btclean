import BtcLean.Impl.ISA.RV64.GrowCode
import BtcLean.Impl.ISA.RV64.GrowSliceRun

/-!
  # The run of the method grow of bytes.Buffer on RV64

  Checked claims:
  * Every run gives the buffer a new slice with the old bytes at its start and
    with room for the new bytes. The method returns the index of the first new
    byte.
-/

namespace BtcLean.Impl.ISA.RV64.BufferGrow

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.BufferGrow (Grown header header_inside fields stored)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

variable {p : Permissions} {lib : Library} {H : GoHeap} {o ptr cap : Word}
  {depth d n top fee : Nat} {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- Every run gives the buffer a slice with room for the new bytes. -/
theorem grow_run (enter : GoEnter p H depth 24 here btcdRV64BufferGrow I start s)
    (needs : Needs p lib H d I start) (deep : 216 + d ≤ depth) (r10 : s.regs 10 = o)
    (r11 : s.regs 11 = word n) (held : HeldBuffer p H ⟨s.regs 2, depth, 24⟩ I o ptr cap msg s.mem)
    (short : cap.toNat < msg.length + n) (most : msg.length + n ≤ top) (small : top < 2 ^ 58)
    (price : ∀ k ≤ rounded (2 * top), H.charge k ≤ fee) (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 10 = word msg.length ∧ Grown p H o msg n s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(o, 40), (s.regs 2 + 8, 16)] fee s.mem t.mem) s := by
  have code : Linked p I start (here, btcdRV64BufferGrow) := grow_text% needs
  have fits := held.holds.fits
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := 168 + d) (rs := [(o, 40)])
    enter (show 48 + (168 + d) ≤ depth by omega) (by decide)
  have own := held.head.callee (k := 48) (d := 168 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have data := held.data.callee (k := 48) (d := 168 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have b : Handles p H layout [(o, 40)] (s.regs 2 - word layout.frame) (s.regs 27) (168 + d) I start
      s.mem [] 0 o 40 (header ptr msg.length cap.toNat) s.mem :=
    { stage := b
      own := own
      mine := .head _
      lined := held.aligned
      holds := fields held
      inside := header_inside }
  have least : H.charge 64 ≤ fee := price 64 (by unfold rounded; omega)
  refine Served.block (opens b code run rfl r10 r11) fun u ⟨run, b, u10, u11, u7⟩ => ?_
  refine Served.block (misses b code run u10 u11 u7 fits short (by omega) (by omega))
    fun u ⟨mem, run, u10, u11, u5, u6, u7⟩ => ?_
  rw [← mem] at b
  refine Served.block (picks b code run u10 u11 u5 u6 u7 (by omega)) fun u ⟨b, next⟩ => ?_
  have paid := b.stage.effect.grown.room
  rcases next with ⟨none, low, at_, a10, a11, a12⟩ | ⟨run, u10, u11, u5, u6, u7, u8⟩
  · -- The first slice has 64 bytes.
    obtain rfl := held.empty none
    refine Stage.make_bytes needs.makes (rs := []) ⟨b.stage.kept, .refl⟩ at_ (grow_text% needs)
      (by omega) (by decide) needs.byte a10 ⟨a11, a12⟩ low (by decide) (by omega)
      (of_decide_eq_true rfl) (by decide) fun t run k fresh => ?_
    have own := fresh.owned b.stage.kept.frame
    refine Served.block (starts ((b.turn k).rebase.forget (fun _ m => m) (by simp [header])) code
      needs.quiet run rfl) fun u ⟨run, c⟩ => ?_
    refine Served.block (returns c code enter.even run) fun u ⟨run, c, u10⟩ => .done ?_
    have ⟨back, effect⟩ := close ((b.turn k).join c).stage run
    exact ⟨back, u10, ⟨t.regs 10, 64, .of_owned (own.after c.stage.effect.grown)
      (fresh.before b.stage.effect.grown).free, c.holds, by simpa using low, by decide,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩, effect.weaken (by omega)⟩
  -- The slice grows to at least twice its capacity.
  refine Served.block (asks b code run u10 u11 u5 u6 u7 u8 fits short (by omega) (by omega))
    fun u ⟨b, at_, u10, u11, u12, u13⟩ => ?_
  have source :
      Source p H ⟨s.regs 2 - word layout.frame, 168 + d, layout.top⟩ s.mem ptr msg.length := by
    simpa [word, StackArea.callee] using (Source.owned data).part 0 msg.length (by omega)
  have size : max (msg.length + n) (2 * cap.toNat) ≤ 2 * top := by omega
  have clear : Clear [(o, 40)] ptr msg.length := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact fun i hi => held.apart i (by omega)
  have now := b.stage.source source
  have bytes : Stored ptr msg u.mem := fun i hi =>
    (b.stage.same source clear i hi).trans (stored held i hi)
  have paid := b.stage.effect.grown.room
  refine (GrowSlice.growSlice_run (d := d) (n := n) (cap := cap.toNat) (msg := msg) (src := ptr)
    (at_.enter b.stage.kept.frame (grow_text% needs) (d := 168 + d) (by omega) (by decide)
      (by decide)) needs le_rfl u10 u11 u12 u13 rfl (by omega) (by omega)
    (fun k le => price k (le.trans (by unfold rounded; omega))) (by omega) (by
      rw [at_.run.stack]
      exact now.enter b.stage.kept.frame le_rfl (by dsimp only; decide)) bytes).bind
    fun t ⟨back, t11, new, t12, least, high, fresh, copy, effect⟩ => ?_
  have own := fresh.owned b.stage.kept.frame
  have stage := b.stage.change (at_.seen (qs := []) effect) nofun nofun (of_decide_eq_true rfl)
    (by decide)
  have away : Clear [(o, 40)] (t.regs 10) msg.length := fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact fun i hi => (b.own.miss fresh.free).flip i (by omega)
  have c : Handles p H layout [(o, 40)] (s.regs 2 - word layout.frame) (s.regs 27) (168 + d) I
      start t.mem _ 0 o 40 [] t.mem :=
    { stage := stage.rebase
      own := b.own.after (at_.seen (qs := []) effect).grown
      mine := .head _
      lined := held.aligned
      holds := nofun
      inside := nofun }
  have wide : new < 2 ^ 62 := by
    unfold rounded at high
    omega
  refine Served.block (installs c code needs.quiet (at_.back back) rfl t11 t12)
    fun u ⟨run, c, u5⟩ => ?_
  refine Served.block (fills c code enter.even run u5 (by omega) (by omega))
    fun u ⟨run, c, u10⟩ => .done ?_
  have ⟨back, effect⟩ := close (stage.join c.stage) run
  have source : Source p H ⟨s.regs 2 - word layout.frame, 168 + d, layout.top⟩ t.mem (t.regs 10)
      msg.length := by simpa [word] using (Source.owned own).part 0 msg.length (by omega)
  exact ⟨back, u10, ⟨t.regs 10, new, .of_owned (own.after c.stage.effect.grown)
    (fresh.before b.stage.effect.grown).free, c.holds, by omega, wide,
    fun i hi => (c.stage.same source away i hi).trans (copy i hi)⟩, effect.weaken (by omega)⟩

end BtcLean.Impl.ISA.RV64.BufferGrow
