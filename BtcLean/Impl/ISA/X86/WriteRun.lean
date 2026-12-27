import BtcLean.Impl.ISA.X86.WireNumber
import BtcLean.Impl.ISA.X86.WriteCode

/-!
  # The run of the method Write of bytes.Buffer on x86-64

  Checked claims:
  * Every run appends the input to the buffer. It returns the size of the input
    and no error.
-/

namespace BtcLean.Impl.ISA.X86.BufferWrite

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret o ptr src : Word} {depth cost size n off : Nat} {I : Word → Prop}
  {start first m : Memory} {l E : Fields} {u : State} {out chunk : List UInt8}
  {post : State → Prop}

/-- A routine copies bytes behind those that a slice already holds. The routine
may write the slice. A copy of no bytes can start anywhere in the slice. -/
theorem _root_.BtcLean.Impl.ISA.X86.Handles.copy (copies : Copies p lib H)
    (b : Handles p H L rs sp g depth I start first l cost o n E m)
    (at_ : Enters btcdAMD64MemmoveBase ret sp g m u)
    (text : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)) (deep : 8 ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (own : GoOwned p H ⟨sp, depth, L.top⟩ I ptr size m)
    (mem : (ptr, size) ∈ rs) (apart : DisjointRead ptr size o n) (stored : Stored ptr out m)
    (dstAt : u.regs 0 = ptr + word off) (srcAt : u.regs 3 = src)
    (sizeAt : u.regs 1 = word chunk.length) (room : out.length + chunk.length ≤ size)
    (low : off ≤ out.length) (behind : 0 < chunk.length → off = out.length) (narrow : size < 2 ^ 63)
    (source : Source p H ⟨sp, depth, L.top⟩ m src chunk.length) (bytes : Stored src chunk m)
    (next : ∀ t, Runs ret sp g t → Handles p H L rs sp g depth I start first l cost o n E t.mem →
      Stored ptr (out ++ chunk) t.mem → Served p lib post t) : Served p lib post u := by
  have frame := b.stage.kept.frame
  have hidden := at_.hidden frame deep
  have count : (u.regs 1).toNat = chunk.length := by
    rw [sizeAt, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have keep {b : Word} {x : List UInt8} (safe : Span (H.Safe sp m) b x.length)
      (held : Stored b x m) : Stored b x u.mem := fun i hi =>
    (hidden.kept _ (safe.2 i hi) fun _ mem => by cases mem).trans (held i hi)
  have safe : Span (H.Safe sp m) ptr out.length :=
    ⟨by have := own.read.1; omega, fun i hi => own.safe.2 i (by omega)⟩
  have own' := at_.owned frame (d := 0) (slots := 8) deep (by omega) own
  have fits : off + chunk.length ≤ size := by omega
  refine (copies I start u (at_.enter frame text deep (by omega) canonical)
    (by rw [srcAt, count]; exact source.1)
    (by rw [dstAt, count]; exact own.write.field _ _ fits)
    (by rw [dstAt, count]; exact own'.off.field _ _ fits)).run fun t ⟨back, moved⟩ => ?_
  rw [dstAt, srcAt] at moved
  have framed := LegacyBuffer.move_frame u.mem (ptr + word off) src (u.regs 1)
  rw [count, ← moved] at framed
  have writes : Changes [(ptr, size)] u.mem t.mem :=
    Changes.framed (fun a k gap => framed a k (gap.storeField _ _ fits)) (List.mem_singleton_self _)
  have owned := own.after hidden.grown
  have e := hidden.mono (qs := [(ptr, size)]) (fun _ mem => by cases mem)
  have total := e.trans (owned.own (C := writerAssert) (List.mem_singleton_self _) writes)
  have stage := b.stage.step total (fun q one => by rwa [List.mem_singleton.mp one])
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
  refine next t (at_.back back)
    ⟨stage, b.own.after total.grown, b.mine, fun q one => ?_, b.inside⟩ ?_
  · refine (total.read ((Source.owned b.own).part q.1 q.2.1 (b.inside q one)).2.1 ?_).trans
      (b.holds q one)
    exact .single (apart.field _ _ (b.inside q one))
  intro k hk
  rcases Nat.eq_zero_or_pos chunk.length with none | some
  · rw [none] at framed
    obtain rfl := List.length_eq_zero_iff.mp none
    have same : Changes [(ptr + word off, 0)] u.mem t.mem :=
      .framed framed (List.mem_singleton_self _)
    simp only [List.append_nil] at hk ⊢
    refine (same _ fun q one => ?_).trans (keep safe stored k hk)
    obtain rfl := List.mem_singleton.mp one
    exact Nat.zero_le _
  rw [moved, behind some]
  exact LegacyBuffer.move_append (keep safe stored) (keep source.2.1 bytes) count (by omega) k hk

variable {link : Word} {d top fee room : Nat} {msg input : List UInt8} {cap : Word} {s : State}

/-- The fields and the bytes of a buffer. -/
theorem _root_.BtcLean.Impl.ISA.X86.BufferGrow.header_at
    (fields : Holds m o (BufferGrow.header ptr msg.length room)) (bytes : Stored ptr msg m)
    (fits : msg.length ≤ room) (small : room < 2 ^ 62) : BufferAt m o ptr (word room) msg := by
  have width : (word room).toNat = room := Nat.mod_eq_of_lt (by omega)
  have first := fields (0, 8, ptr) (.head _)
  exact {
    base := by simpa [word] using first
    size := fields (8, 8, word msg.length) (by simp [BufferGrow.header])
    room := fields (16, 8, word room) (by simp [BufferGrow.header])
    unread := fields (24, 8, 0) (by simp [BufferGrow.header])
    fits := by rwa [width]
    small := by rwa [width]
    bytes := Wire.stored_argument bytes (by omega) }

/-- The method copies the input and returns. -/
theorem ends (b : Handles p H layout [(o, 40)] sp g depth I start s.mem [(40, 8, link)] 0 o 40
      (BufferGrow.header ptr (msg.length + input.length) room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWrite))
    (move : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)) (user : Canonical p)
    (memmove : Copies p lib H) (deep : 8 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 107) sp g s) (r0 : s.regs 0 = o) (r3 : s.regs 3 = src)
    (r1 : s.regs 1 = word input.length) (r2 : s.regs 2 = word msg.length)
    (fits : msg.length + input.length ≤ room) (small : room < 2 ^ 62)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I ptr room s.mem)
    (apart : DisjointRead o 40 ptr room) (stored : Stored ptr msg s.mem)
    (source : Source p H ⟨sp, depth, layout.top⟩ s.mem src input.length)
    (bytes : Stored src input s.mem) (clear : Clear [(o, 40), (ptr, room)] src input.length) :
    Served p lib (fun t => Runs link (sp + word 48) g t ∧
      Handles p H layout [(o, 40), (ptr, room)] sp g depth I start s.mem [(40, 8, link)] 0 o 40
        (BufferGrow.header ptr (msg.length + input.length) room) t.mem ∧
      Stored ptr (msg ++ input) t.mem ∧ t.regs 0 = word input.length ∧ t.regs 3 = 0 ∧
      t.regs 1 = 0) s := by
  refine Served.block (copies b code user deep run r0 r3 r1 r2 fits small)
    fun u ⟨m, j, le, behind, next⟩ => ?_
  have part : Source p H ⟨sp, depth, layout.top⟩ s.mem ptr msg.length := by
    simpa [word] using (Source.owned own).part 0 msg.length (by omega)
  have away : Clear [(o, 40)] ptr msg.length := .single fun i hi => apart i (by omega)
  have all : ∀ q ∈ [(o, 40)], q ∈ [(o, 40), (ptr, room)] := fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact .head _
  rcases next with ⟨run, same, b2, at_, u6⟩ | ⟨b2, at_, u0, u3, u1⟩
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
    rw [← same] at b2
    refine Served.block (leaves b2 code user canonical run u6)
      fun v ⟨run, mem, v0, v3, v1⟩ => .done ?_
    rw [← mem] at b2
    refine ⟨run, b2.widen all, ?_, v0, v3, v1⟩
    rw [List.append_nil]
    exact fun i hi => (b2.stage.same part away i hi).trans (stored i hi)
  refine (b2.widen all).copy memmove at_ move deep (by decide) (own.after b2.stage.effect.grown)
    (.tail _ (.head _)) apart.flip
    (fun i hi => (b2.stage.same part away i hi).trans (stored i hi)) u0 u3 u1 fits le behind
    (by omega) (b2.stage.source source)
    (fun i hi => (b2.stage.same source (fun q one => clear q (all q one)) i hi).trans (bytes i hi))
    fun t run b3 held => ?_
  refine Served.block (copied b3 code user run) fun u ⟨run, same, u6⟩ => ?_
  rw [← same] at b3 held
  have b3 := b3.forget (l' := [(40, 8, link)]) (by simp) fun _ m => m
  refine Served.block (leaves b3 code user canonical run u6)
    fun v ⟨run, mem, v0, v3, v1⟩ => .done ?_
  rw [← mem] at b3 held
  exact ⟨run, b3, held, v0, v3, v1⟩

/-- Every run appends the input. -/
theorem write_run (enter : GoEnter p H depth 40 here btcdAMD64BufferWrite I start s)
    (code : Linked p I start (here, btcdAMD64BufferWrite))
    (needs : BufferGrow.Needs p lib H d I start) (deep : 288 + d ≤ depth) (r0 : s.regs 0 = o)
    (r3 : s.regs 3 = src) (r1 : s.regs 1 = word input.length)
    (held : HeldBuffer p H ⟨s.regs 4, depth, 40⟩ I o ptr cap msg s.mem)
    (most : msg.length + input.length ≤ top) (small : top < 2 ^ 58)
    (price : ∀ k ≤ rounded (2 * top), H.charge k ≤ fee) (room : fee ≤ H.room s.mem)
    (source : Source p H ⟨s.regs 4, depth, 40⟩ s.mem src input.length)
    (bytes : Stored src input s.mem)
    (clear : Clear [(o, 40), (ptr, cap.toNat)] src input.length) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = word input.length ∧ t.regs 3 = 0 ∧
      t.regs 1 = 0 ∧ Appends p H o ptr cap (msg ++ input) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(o, 40), (ptr, cap.toNat), (s.regs 4 + 8, 32)] fee
        s.mem t.mem) s := by
  have user := needs.user
  have fits := held.holds.fits
  have wide := held.holds.small
  obtain ⟨sp, base, run, b, close⟩ := Stage.place (L := layout) (d := 248 + d)
    (rs := [(o, 40), (ptr, cap.toNat)]) enter (show 40 + (248 + d) ≤ depth by omega) (by decide)
  have seat : (StackArea.mk (s.regs 4) depth 40).callee 40 (248 + d) layout.top =
      ⟨sp, 248 + d, layout.top⟩ := by rw [← base]; rfl
  have own := held.head.callee (k := 40) (d := 248 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have data := held.data.callee (k := 40) (d := 248 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have source := source.callee (k := 40) (d := 248 + d) (top := layout.top) enter.frame.held
    (by dsimp only; omega) (by dsimp only; decide)
  rw [seat] at own data source
  have same : word cap.toNat = cap := by simp [word]
  have b1 : Handles p H layout [(o, 40)] sp (s.regs 14) (248 + d) I start s.mem
      [(40, 8, readLE s.mem (s.regs 4) 8)] 0 o 40
      (BufferGrow.header ptr msg.length cap.toNat) s.mem :=
    { stage := ⟨b.kept, .refl⟩
      own := own
      mine := .head _
      holds := by
        simpa [BufferGrow.header, Holds, word, same] using
          And.intro held.holds.base ⟨held.holds.size, held.holds.room, held.holds.unread⟩
      inside := by simp [BufferGrow.header] }
  have few : input.length < 2 ^ 62 := by omega
  refine Served.block (opens b1 code user (by omega) run r0 r3 r1 fits wide few)
    fun u ⟨m, next⟩ => ?_
  have canonical := enter.canonical
  have move := needs.texts (btcdAMD64MemmoveBase, btcdAMD64Memmove) (by simp [BufferGrow.texts])
  have part : Source p H ⟨sp, 248 + d, layout.top⟩ s.mem ptr msg.length := by
    simpa [word] using (Source.owned data).part 0 msg.length (by omega)
  have away : Clear [(o, 40)] ptr msg.length := .single fun i hi => held.apart i (by omega)
  have clear1 : Clear [(o, 40)] src input.length := .single (clear _ (.head _))
  have old := BufferGrow.stored held
  rcases next with ⟨fits, run, mem, b2, u0, u3, u1, u2⟩ | ⟨short, b2, at_, u0, u3⟩
  · -- The input fits behind the old bytes.
    rw [← mem] at b2
    refine (ends b2.rebase code move user needs.copies (by omega) canonical run u0 u3 u1 u2 fits
      wide (data.after b2.stage.effect.grown) held.apart
      (fun i hi => (b2.stage.same part away i hi).trans (old i hi)) (b2.stage.source source)
      (fun i hi => (b2.stage.same source clear1 i hi).trans (bytes i hi)) clear).bind
      fun t ⟨run, b3, held', t0, t3, t1⟩ => .done ?_
    have ⟨back, effect⟩ := close ((b2.widen (qs := [(o, 40), (ptr, cap.toNat)]) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact .head _).stage.join b3.stage) run
    refine ⟨back, t0, t3, t1, ⟨ptr, cap, ?_, .inl ⟨rfl, rfl⟩⟩, effect.weaken (by omega)⟩
    rw [← List.length_append] at b3 fits
    rw [← same]
    exact BufferGrow.header_at b3.holds held' fits wide
  -- The method grow replaces the slice.
  have deep' : 8 ≤ 248 + d := by omega
  have frame := b2.stage.kept.frame
  have now := b2.turn (b2.stage.kept.entered at_ deep')
  have inner : HeldBuffer p H ⟨u.regs 4, 240 + d, 24⟩ I o ptr cap msg u.mem :=
    { head := at_.owned frame (by omega) (by decide) b2.own
      data := at_.owned frame (by omega) (by decide) (data.after b2.stage.effect.grown)
      aligned := held.aligned
      apart := held.apart
      nil := held.nil
      holds := by
        rw [← same]
        exact BufferGrow.header_at now.holds
          (fun i hi => (now.stage.same part away i hi).trans (old i hi)) fits wide }
  refine (BufferGrow.grow_run (d := d) (top := top) (fee := fee) (at_.enter frame
    (needs.texts _ (by simp [BufferGrow.texts])) (d := 240 + d) (by omega) (by decide) (by decide))
    needs le_rfl u0 u3 inner short most small price (by
      have := now.stage.effect.grown.room
      omega)).bind fun t ⟨back, t0, ⟨q, new, fresh, fields, fits', wide', copy⟩, effect⟩ => ?_
  have ⟨e, stage⟩ := b2.stage.visit (qs := [(o, 40)]) (n := 16) at_ deep' effect (fun _ m => m)
    (fun q one => by obtain rfl := List.mem_singleton.mp one; exact b2.own)
    (of_decide_eq_true rfl) (by decide)
  have own' := fresh.owned (at_.frame frame deep')
  have total := fresh.before now.stage.effect.grown
  have apart' : DisjointRead o 40 q new := (own.miss total.free).flip
  have b3 : Handles p H layout [(o, 40)] sp (s.regs 14) (248 + d) I start t.mem _ 0 o 40 _ t.mem :=
    { stage := ⟨stage.kept, .refl⟩
      own := b2.own.after e.grown
      mine := .head _
      holds := fields
      inside := by simp [BufferGrow.header] }
  refine Served.block (grown b3 code user (at_.back back) t0)
    fun v ⟨mem, run, v0, v3, v1, v2⟩ => ?_
  rw [← mem] at b3 copy own' stage
  have clear' : Clear [(o, 40), (q, new)] src input.length := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact clear _ (.head _)
    exact GoHeap.free_apart total.free (source.2.1.mono fun _ s => s.live)
  have b3 := b3.forget (l' := [(40, 8, readLE s.mem (s.regs 4) 8)]) (by simp) fun _ m => m
  refine (ends b3 code move user needs.copies (by omega) canonical run v0 v3 v1 v2 fits' wide' own'
    apart' copy (stage.source source)
    (fun i hi => (stage.same source clear1 i hi).trans (bytes i hi)) clear').bind
    fun z ⟨run, b4, held', z0, z3, z1⟩ => .done ?_
  have last : Stage p H layout [(o, 40)] sp (s.regs 14) (248 + d) I start s.mem _ _ z.mem :=
    ⟨b4.stage.kept, stage.effect.absorb total.free (b4.stage.effect.mono fun r one =>
      ⟨r, by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at one ⊢
        tauto, .refl r⟩)⟩
  have ⟨back, effect⟩ := close (last.widen (qs := [(o, 40), (ptr, cap.toNat)]) fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact .head _) run
  have final := (own'.after b4.stage.effect.grown)
  have width : (word new).toNat = new := Nat.mod_eq_of_lt (by omega)
  refine ⟨back, z0, z3, z1, ⟨q, word new, ?_, .inr ?_⟩, effect.weaken (by omega)⟩
  · rw [← List.length_append] at b4 fits'
    exact BufferGrow.header_at b4.holds held' fits' wide'
  rw [width]
  exact ⟨final.read, final.write, total.free, fun i hi => (final.safe.2 i hi).live⟩

end BtcLean.Impl.ISA.X86.BufferWrite
