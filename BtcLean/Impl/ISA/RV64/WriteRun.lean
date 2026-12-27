import BtcLean.Impl.ISA.RV64.GrowRun
import BtcLean.Impl.ISA.RV64.WriteCode

/-!
  # The run of the method Write of bytes.Buffer on RV64

  Checked claims:
  * Every run appends the input to the buffer. It returns the size of the input
    and no error.
-/

namespace BtcLean.Impl.ISA.RV64.BufferWrite

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.ISA.BufferGrow (Grown header header_at header_inside fields stored)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret o ptr src : Word} {depth cost size n off : Nat} {I : Word → Prop}
  {start first m : Memory} {l E : Fields} {u : State} {out chunk : List UInt8}
  {post : State → Prop}

/-- A routine copies bytes behind those that a slice already holds. The routine
may write the slice. A copy of no bytes can start anywhere in the slice. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Buffer.Handles.copy (moves : Moves p lib)
    (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (at_ : Enters btcdRV64MemmoveBase ret sp g m u)
    (text : Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove))
    (even : ret &&& ~~~1 = ret) (own : GoOwned p H ⟨sp, depth, L.top⟩ I ptr size m)
    (mem : (ptr, size) ∈ rs) (apart : DisjointRead ptr size o n) (stored : Stored ptr out m)
    (dstAt : u.regs 10 = ptr + word off) (srcAt : u.regs 11 = src)
    (sizeAt : u.regs 12 = word chunk.length) (room : out.length + chunk.length ≤ size)
    (low : off ≤ out.length) (behind : 0 < chunk.length → off = out.length) (narrow : size < 2 ^ 63)
    (source : Source p H ⟨sp, depth, L.top⟩ m src chunk.length) (bytes : Stored src chunk m)
    (next : ∀ t, Runs ret sp g t → Handles p H L rs sp g depth I start first l cost o n E t.mem →
      Stored ptr (out ++ chunk) t.mem → Served p lib post t) : Served p lib post u := by
  have count : (u.regs 12).toNat = chunk.length := by
    rw [sizeAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have fits : off + chunk.length ≤ size := by omega
  refine moves.run ⟨at_.run.pc, by rw [at_.mem]; exact text.now b.stage.kept.frame,
    by rw [at_.link]; exact even, by rw [srcAt, count]; exact source.1, by
      rw [dstAt, count]
      exact own.write.field _ _ fits⟩
    fun t reply => ?_
  have moved := reply.mem
  rw [at_.mem, dstAt, srcAt] at moved
  have framed := LegacyBuffer.move_frame m (ptr + word off) src (u.regs 12)
  rw [count, ← moved] at framed
  have writes : Changes [(ptr, size)] m t.mem :=
    Changes.framed (fun a k gap => framed a k (gap.storeField _ _ fits)) (List.mem_singleton_self _)
  have total := own.own (C := writerAssert) (List.mem_singleton_self _) writes
  have stage := b.stage.step total (fun q one => by rwa [List.mem_singleton.mp one])
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
  refine next t (at_.back ⟨reply.pc, reply.stack, reply.thread⟩)
    ⟨stage, b.own.after total.grown, b.mine, b.lined, fun q one => ?_, b.inside⟩ ?_
  · refine (total.read ((Source.owned b.own).part q.1 q.2.1 (b.inside q one)).2.1 ?_).trans
      (b.holds q one)
    exact .single (apart.field _ _ (b.inside q one))
  intro k hk
  rcases Nat.eq_zero_or_pos chunk.length with none | some
  · rw [none] at framed
    obtain rfl := List.length_eq_zero_iff.mp none
    have same : Changes [(ptr + word off, 0)] m t.mem := .framed framed (List.mem_singleton_self _)
    simp only [List.append_nil] at hk ⊢
    refine (same _ fun q one => ?_).trans (stored k hk)
    obtain rfl := List.mem_singleton.mp one
    exact Nat.zero_le _
  rw [moved, behind some]
  exact LegacyBuffer.move_append stored bytes count (by omega) k hk

variable {link : Word} {d top fee room : Nat} {msg input : List UInt8} {cap : Word} {s : State}

/-- The method copies the input and returns. -/
theorem ends (b : Handles p H layout [(o, 40)] sp g depth I start s.mem [(0, 8, link)] 0 o 40
      (header ptr (msg.length + input.length) room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWrite))
    (move : Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove)) (moves : Moves p lib)
    (even : link &&& ~~~1 = link) (run : Runs (here + 100) sp g s) (r10 : s.regs 10 = o)
    (r11 : s.regs 11 = src) (r12 : s.regs 12 = word input.length) (r5 : s.regs 5 = word msg.length)
    (fits : msg.length + input.length ≤ room) (small : room < 2 ^ 62)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I ptr room s.mem)
    (apart : DisjointRead o 40 ptr room) (stored : Stored ptr msg s.mem)
    (source : Source p H ⟨sp, depth, layout.top⟩ s.mem src input.length)
    (bytes : Stored src input s.mem) (clear : Clear [(o, 40), (ptr, room)] src input.length) :
    Served p lib (fun t => Runs link (sp + word 40) g t ∧
      Handles p H layout [(o, 40), (ptr, room)] sp g depth I start s.mem [(0, 8, link)] 0 o 40
        (header ptr (msg.length + input.length) room) t.mem ∧
      Stored ptr (msg ++ input) t.mem ∧ t.regs 10 = word input.length ∧ t.regs 11 = 0 ∧
      t.regs 12 = 0) s := by
  refine Served.block (copies b code run r10 r11 r12 r5 fits small)
    fun u ⟨j, le, behind, next⟩ => ?_
  have part : Source p H ⟨sp, depth, layout.top⟩ s.mem ptr msg.length := by
    simpa [word] using (Source.owned own).part 0 msg.length (by omega)
  have away : Clear [(o, 40)] ptr msg.length := .single fun i hi => apart i (by omega)
  have all : ∀ q ∈ [(o, 40)], q ∈ [(o, 40), (ptr, room)] := fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact .head _
  rcases next with ⟨run, b2, at_, u12⟩ | ⟨b2, at_, u10, u11, u12⟩
  · -- Only an empty input can lie in the slice of the buffer.
    have none : input = [] := by
      by_contra some
      have pos := List.length_pos_iff.mpr some
      have inside := clear (ptr, room) (.tail _ (.head _)) 0 pos
      rw [at_, behind pos] at inside
      have width : (word msg.length).toNat = msg.length := Nat.mod_eq_of_lt (by omega)
      rw [show ptr + word msg.length + word 0 - ptr = word msg.length by
        change ptr + word msg.length + 0 - ptr = _
        ring, width] at inside
      omega
    subst none
    refine Served.block (leaves b2 code even run u12)
      fun v ⟨run, mem, v10, v11, v12⟩ => .done ?_
    rw [← mem] at b2
    refine ⟨run, b2.widen all, ?_, v10, v11, v12⟩
    rw [List.append_nil]
    exact fun i hi => (b2.stage.same part away i hi).trans (stored i hi)
  refine (b2.widen all).copy moves at_ move (by decide) (own.after b2.stage.effect.grown)
    (.tail _ (.head _)) apart.flip
    (fun i hi => (b2.stage.same part away i hi).trans (stored i hi)) u10 u11 u12 fits le behind
    (by omega) (b2.stage.source source)
    (fun i hi => (b2.stage.same source (fun q one => clear q (all q one)) i hi).trans (bytes i hi))
    fun t run b3 held => ?_
  refine Served.block (copied b3 code run) fun u ⟨run, same, u12⟩ => ?_
  rw [← same] at b3 held
  have b3 := b3.forget (l' := [(0, 8, link)]) (by simp) fun _ m => m
  refine Served.block (leaves b3 code even run u12)
    fun v ⟨run, mem, v10, v11, v12⟩ => .done ?_
  rw [← mem] at b3 held
  exact ⟨run, b3, held, v10, v11, v12⟩

/-- Every run appends the input. -/
theorem write_run (enter : GoEnter p H depth 40 here btcdRV64BufferWrite I start s)
    (code : Linked p I start (here, btcdRV64BufferWrite))
    (needs : BufferGrow.Needs p lib H d I start) (deep : 256 + d ≤ depth) (r10 : s.regs 10 = o)
    (r11 : s.regs 11 = src) (r12 : s.regs 12 = word input.length)
    (held : HeldBuffer p H ⟨s.regs 2, depth, 40⟩ I o ptr cap msg s.mem)
    (most : msg.length + input.length ≤ top) (small : top < 2 ^ 58)
    (price : ∀ k ≤ rounded (2 * top), H.charge k ≤ fee) (room : fee ≤ H.room s.mem)
    (source : Source p H ⟨s.regs 2, depth, 40⟩ s.mem src input.length)
    (bytes : Stored src input s.mem)
    (clear : Clear [(o, 40), (ptr, cap.toNat)] src input.length) :
    Served p lib (fun t => Back s t ∧ t.regs 10 = word input.length ∧ t.regs 11 = 0 ∧
      t.regs 12 = 0 ∧ Appends p H o ptr cap (msg ++ input) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(o, 40), (ptr, cap.toNat), (s.regs 2 + 8, 32)] fee
        s.mem t.mem) s := by
  have fits := held.holds.fits
  have wide := held.holds.small
  obtain ⟨sp, base, run, b, close⟩ := Stage.place (L := layout) (d := 216 + d)
    (rs := [(o, 40), (ptr, cap.toNat)]) enter (show 40 + (216 + d) ≤ depth by omega) (by decide)
  have seat : (StackArea.mk (s.regs 2) depth 40).callee 40 (216 + d) layout.top =
      ⟨sp, 216 + d, layout.top⟩ := by rw [← base]; rfl
  have own := held.head.callee (k := 40) (d := 216 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have data := held.data.callee (k := 40) (d := 216 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have source := source.callee (k := 40) (d := 216 + d) (top := layout.top) enter.frame.held
    (by dsimp only; omega) (by dsimp only; decide)
  rw [seat] at own data source
  have same : word cap.toNat = cap := by simp [word]
  have b1 : Handles p H layout [(o, 40)] sp (s.regs 27) (216 + d) I start s.mem [] 0 o 40
      (header ptr msg.length cap.toNat) s.mem :=
    { stage := ⟨b.kept, .refl⟩
      own := own
      mine := .head _
      lined := held.aligned
      holds := fields held
      inside := header_inside }
  have few : input.length < 2 ^ 62 := by omega
  have all : ∀ q ∈ [(o, 40)], q ∈ [(o, 40), (ptr, cap.toNat)] := fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact .head _
  refine Served.block (opens b1 code run rfl r10 r11 r12 fits wide few) fun u next => ?_
  have move := needs.texts (btcdRV64MemmoveBase, btcdRV64Memmove) (by simp [BufferGrow.texts])
  have part : Source p H ⟨sp, 216 + d, layout.top⟩ s.mem ptr msg.length := by
    simpa [word] using (Source.owned data).part 0 msg.length (by omega)
  have away : Clear [(o, 40)] ptr msg.length := .single fun i hi => held.apart i (by omega)
  have clear1 : Clear [(o, 40)] src input.length := .single (clear _ (.head _))
  have old := stored held
  rcases next with ⟨fits, run, b2, u10, u11, u12, u5⟩ | ⟨short, b2, at_, u10, u11⟩
  · -- The input fits behind the old bytes.
    refine (ends b2.rebase code move needs.moves enter.even run u10 u11 u12 u5 fits
      wide (data.after b2.stage.effect.grown) held.apart
      (fun i hi => (b2.stage.same part away i hi).trans (old i hi)) (b2.stage.source source)
      (fun i hi => (b2.stage.same source clear1 i hi).trans (bytes i hi)) clear).bind
      fun t ⟨run, b3, held', t10, t11, t12⟩ => .done ?_
    have ⟨back, effect⟩ := close ((b2.widen all).stage.join b3.stage) run
    refine ⟨back, t10, t11, t12, ⟨ptr, cap, ?_, .inl ⟨rfl, rfl⟩⟩, effect.weaken (by omega)⟩
    rw [← List.length_append] at b3 fits
    rw [← same]
    exact header_at b3.holds held' fits wide
  -- The method grow replaces the slice.
  have frame := b2.stage.kept.frame
  have paid := b2.stage.effect.grown.room
  have inner : HeldBuffer p H ⟨sp, 216 + d, 24⟩ I o ptr cap msg u.mem :=
    { head := b2.own.enter frame le_rfl (by dsimp only; decide)
      data := (data.after b2.stage.effect.grown).enter frame le_rfl (by dsimp only; decide)
      aligned := held.aligned
      apart := held.apart
      nil := held.nil
      holds := by
        rw [← same]
        exact header_at b2.holds
          (fun i hi => (b2.stage.same part away i hi).trans (old i hi)) fits wide }
  refine (BufferGrow.grow_run (d := d) (top := top) (fee := fee) (at_.enter frame
    (needs.texts _ (by simp [BufferGrow.texts])) (d := 216 + d) (by omega) (by decide) (by decide))
    needs le_rfl u10 u11 (by rw [at_.run.stack]; exact inner) short most small price (by
      omega)).bind fun t ⟨back, t10, ⟨q, new, fresh, fields, fits', wide', copy⟩, effect⟩ => ?_
  have e := at_.seen (qs := [(o, 40)]) effect
  have stage := b2.stage.change e (fun _ m => m)
    (fun q one => by obtain rfl := List.mem_singleton.mp one; exact b2.own)
    (of_decide_eq_true rfl) (by decide)
  have own' := fresh.owned frame
  have total := fresh.before b2.stage.effect.grown
  have apart' : DisjointRead o 40 q new := (own.miss total.free).flip
  have b3 : Handles p H layout [(o, 40)] sp (s.regs 27) (216 + d) I start t.mem _ 0 o 40 _ t.mem :=
    { stage := ⟨stage.kept, .refl⟩
      own := b2.own.after e.grown
      mine := .head _
      lined := held.aligned
      holds := fields
      inside := header_inside }
  refine Served.block (grown b3 code (at_.back back) t10)
    fun v ⟨mem, run, v10, v11, v12, v5⟩ => ?_
  rw [← mem] at b3 copy own' stage
  have clear' : Clear [(o, 40), (q, new)] src input.length := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact clear _ (.head _)
    exact GoHeap.free_apart total.free (source.2.1.mono fun _ s => s.live)
  have b3 := b3.forget (l' := [(0, 8, s.regs 1)]) (by simp) fun _ m => m
  refine (ends b3 code move needs.moves enter.even run v10 v11 v12 v5 fits' wide' own'
    apart' copy (stage.source source)
    (fun i hi => (stage.same source clear1 i hi).trans (bytes i hi)) clear').bind
    fun z ⟨run, b4, held', z10, z11, z12⟩ => .done ?_
  have last : Stage p H layout [(o, 40)] sp (s.regs 27) (216 + d) I start s.mem _ _ z.mem :=
    ⟨b4.stage.kept, stage.effect.absorb total.free (b4.stage.effect.mono fun r one =>
      ⟨r, by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at one ⊢
        tauto, .refl r⟩)⟩
  have ⟨back, effect⟩ := close (last.widen (qs := [(o, 40), (ptr, cap.toNat)]) all) run
  have final := own'.after b4.stage.effect.grown
  have width : (word new).toNat = new := Nat.mod_eq_of_lt (by omega)
  refine ⟨back, z10, z11, z12, ⟨q, word new, ?_, .inr ?_⟩, effect.weaken (by omega)⟩
  · rw [← List.length_append] at b4 fits'
    exact header_at b4.holds held' fits' wide'
  rw [width]
  exact ⟨final.read, final.write, total.free, fun i hi => (final.safe.2 i hi).live⟩

end BtcLean.Impl.ISA.RV64.BufferWrite
