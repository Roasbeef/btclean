import BtcLean.Impl.ISA.RV64.ExecuteEmptyStore
import BtcLean.Impl.ISA.RV64.ExecuteProofObject
import BtcLean.Impl.ISA.RV64.ExecuteSigLeave
import BtcLean.Impl.ISA.RV64.ExecuteSigStore
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.OpCheckSigPushed
import BtcLean.Impl.ISA.RV64.OpCheckSigRoom
import BtcLean.Impl.ISA.RV64.OpCheckSigTest
import BtcLean.Impl.ISA.RV64.OpCheckSigVerdict

/-!
  # The RV64 CHECKSIG opcode pushes its verdict

  Checked claims:
  * The true item is a new object of one byte. The false item is empty.
  * The opcode returns a nil error and the stack has one more item.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {m : Memory}
  {bit : Bool} {spent d e : Nat} {s : State} {main ptr : Word}

/-- The push leaves the words of the frame alone. -/
private theorem word_kept (frame : Frame p H S V E a c script sig key)
    (env : Env p H S V E a c flags script sig key m) (room : Room p main c d m)
    (off : ∀ i, i < 24 → a.Off (StackPush.slot main d + word i)) (len cap : Word) {k : Nat}
    (le : k + 8 ≤ 1104) :
    readLE (StackPush.write m c.vm main d ptr len cap) (a.sp + word k) 8 =
      readLE m (a.sp + word k) 8 := by
  have held := frame.place.held
  have top := frame.top
  have base {b : Word} {l : Nat} (span : Span a.Off b l) : DisjointRead b l (a.sp + word k) 8 :=
    (held.apart (off := k) (n := 8) span (by omega)).flip
  refine StackPush.read ?_ (base ⟨room.slot.1.1, off⟩) _ _ _ _
  exact base ((env.engine.field 296 8 (by decide)).mono fun _ h => h.away)

/-- The push leaves both return links alone. -/
private theorem links_kept (frame : Frame p H S V E a c script sig key)
    (env : Env p H S V E a c flags script sig key m)
    (slots : Slots a.sp c key.length sig.length m) (room : Room p main c d m)
    (off : ∀ i, i < 24 → a.Off (StackPush.slot main d + word i)) (len cap : Word) :
    readLE (StackPush.write m c.vm main d ptr len cap) a.sp 8 = c.back ∧
      readLE (StackPush.write m c.vm main d ptr len cap) (a.sp + 1056) 8 = c.outer := by
  have first := word_kept (ptr := ptr) frame env room off len cap (k := 0) (by decide)
  rw [show a.sp + word 0 = a.sp from BitVec.add_zero _] at first
  exact ⟨first.trans slots.link,
    (word_kept (ptr := ptr) frame env room off len cap (k := 1056) (by decide)).trans slots.outer⟩

/-- A step of the opcode keeps the header of the main stack. -/
theorem Room.after {heap : Memory} (room : Room p main c d m)
    (engine : Span (a.Input p H m) c.vm 440) (step : a.Step H spent m heap) :
    Room p main c d heap := by
  have word (off : Nat) (fits : off + 8 ≤ 24) :
      readLE heap (c.vm + 288 + BitVec.ofNat 64 off) 8 =
        readLE m (c.vm + 288 + BitVec.ofNat 64 off) 8 :=
    step.read ((engine.field 288 24 (by decide)).field off 8 fits)
  exact { room with header := ⟨(word 0 (by decide)).trans room.header.1,
    (word 8 (by decide)).trans room.header.2.1, (word 16 (by decide)).trans room.header.2.2⟩ }

/-- The opcode stores the selected item and returns. -/
theorem publish (frame : Frame p H S V E a c script sig key)
    (env : Env p H S V E a c flags script sig key s.mem)
    (slots : Slots a.sp c key.length sig.length s.mem) (room : Room p main c d s.mem)
    (off : ∀ i, i < 24 → a.Off (StackPush.slot main d + word i))
    (step : a.Step H spent m s.mem) (pc : s.pc = btcdRV64OpcodeCheckSigBase + 2196)
    (stack : s.regs 2 = a.sp) (thread : s.regs 27 = c.thread) (engine : s.regs 16 = c.vm)
    (len : s.regs 5 = word bit.toNat)
    (item : if bit then Span p.readable (s.regs 10) 1 ∧ s.mem (s.regs 10) = 1 ∧
      ¬H.live m (s.regs 10) ∧ H.live s.mem (s.regs 10) else s.regs 10 = 0) :
    CheckedArrives p s (Pushed p H a c main d bit spent m) := by
  have held := frame.place.held
  have lined := frame.place.aligned
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have ex := frame.code _ opcode
  have image := (env.code _ opcode).2
  have top := frame.top
  obtain ⟨⟨_, r1, m1⟩, path1, pc1, sp1, g1, vm1, len1, main1, depth1, ptr1, mem1⟩ :=
    from_pc pc (sigRoom (r := s.regs) (slots := c.rows) image ex engine
      (env.engine.mono fun _ h => h.read) lined.2.2 room.header room.space
      (by have := room.wide; omega))
  dsimp only at pc1 sp1 g1 vm1 len1 main1 depth1 ptr1 mem1
  subst pc1 mem1
  obtain ⟨⟨_, r2, m2⟩, path2, pc2, sp2, g2, mem2⟩ := storeSig (r := r1) (d := d) image ex
    (Deletion.codeApart room.engine.1 ex.2) (Deletion.codeApart room.slot.1 ex.2) room.engine.1
    lined.2.2 room.slot.1 room.slot.2.1 room.engine.2 room.slot.2.2
    ⟨room.barrier, env.barrier.1.mono fun _ h => h.read⟩ env.barrier.2 vm1 main1 depth1
  dsimp only at pc2 sp2 g2 mem2
  subst pc2
  rw [ptr1, len1, len] at mem2
  have read : Span p.readable a.sp 8 := by
    simpa [word] using held.high (off := 0) (n := 8) held.read (by omega)
  obtain ⟨back, outer⟩ := links_kept frame env slots room off _ _ (ptr := _)
  rw [← mem2] at back outer
  obtain ⟨t, path3, pc3, sp3, g3, mem3, nil3, zero3⟩ := returns_arrive
    (leaveCheckSig (r := r2) (CheckedTrace.mapped (path1.trans path2) image ex.2) ex
      (sp2.trans (sp1.trans stack)) back frame.even ⟨lined.1, read⟩)
  exact ⟨t, (path1.trans path2).trans path3, pc3, sp3, g3.trans (g2.trans (g1.trans thread)),
    (congrArg (readLE · _ 8) mem3).trans outer, ⟨nil3, zero3⟩, _, _, step, mem3.trans mem2, item⟩

/-- The opcode stores the empty item for an empty signature and returns. -/
theorem publishEmpty (frame : Frame p H S V E a c script sig key)
    (env : Env p H S V E a c flags script sig key s.mem)
    (slots : Slots a.sp c key.length sig.length s.mem) (room : Room p main c d s.mem)
    (off : ∀ i, i < 24 → a.Off (StackPush.slot main d + word i))
    (step : a.Step H spent m s.mem) (pc : s.pc = btcdRV64OpcodeCheckSigBase + 2384)
    (stack : s.regs 2 = a.sp) (thread : s.regs 27 = c.thread) :
    CheckedArrives p s (Pushed p H a c main d false spent m) := by
  have held := frame.place.held
  have lined := frame.place.aligned
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have ex := frame.code _ opcode
  have image := (env.code _ opcode).2
  have top := frame.top
  have read (k : Nat) (le : k + 8 ≤ 1104) : Span p.readable (a.sp + word k) 8 :=
    held.high held.read (by omega)
  have wide := (held.base held.write).1
  have align : (a.sp + word 1096).toNat % 8 = 0 := by
    have := lined.1
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨⟨_, r1, m1⟩, path1, pc1, sp1, g1, vm1, main1, depth1, mem1⟩ :=
    from_pc pc (emptySlot (r := s.regs) image ex stack ⟨align, read 1096 (by decide)⟩
      slots.engine (env.engine.mono fun _ h => h.read) lined.2.2 room.header room.space room.wide)
  dsimp only at pc1 sp1 g1 vm1 main1 depth1 mem1
  subst pc1 mem1
  obtain ⟨⟨_, r2, m2⟩, path2, pc2, sp2, g2, mem2⟩ := storeEmptyResult (r := r1) (d := d) image ex
    (Deletion.codeApart room.engine.1 ex.2) (Deletion.codeApart room.slot.1 ex.2) room.engine.1
    lined.2.2 room.slot.1 room.slot.2.1 room.engine.2 room.slot.2.2
    ⟨room.barrier, env.barrier.1.mono fun _ h => h.read⟩ env.barrier.2 vm1 main1 depth1
  dsimp only at pc2 sp2 g2 mem2
  subst pc2
  obtain ⟨back, outer⟩ := links_kept frame env slots room off _ _ (ptr := _)
  rw [← mem2] at back outer
  obtain ⟨t, path3, pc3, sp3, g3, mem3, nil3, zero3⟩ := returns_arrive
    (leaveEmptyCheckSig (r := r2) (CheckedTrace.mapped (path1.trans path2) image ex.2) ex
      (sp2.trans sp1) back frame.even ⟨lined.1, by
        have := read 0 (by decide)
        rwa [show a.sp + word 0 = a.sp from BitVec.add_zero _] at this⟩)
  exact ⟨t, (path1.trans path2).trans path3, pc3, sp3, g3.trans (g2.trans (g1.trans thread)),
    (congrArg (readLE · _ 8) mem3).trans outer, ⟨nil3, zero3⟩, _, 0, step, mem3.trans mem2, rfl⟩

/-- The policy bit that forbids a failed check with a signature is clear. -/
theorem flagWord_nullFail (flags : Script.Flags) : Spend.flagWord flags &&& 512 = 0 := by
  cases flags
  decide +revert +kernel

/-- Every run from the verdict pushes it and returns. -/
theorem Verdict.push (verdict : Verdict p H S V E a c flags script sig key bit spent m s)
    (frame : Frame p H S V E a c script sig key)
    (start : Env p H S V E a c flags script sig key m) (room : Room p main c d m)
    (keep : Span (a.Input p H m) (StackPush.slot main d) 24)
    (type : Span (a.Input p H m) btcdRV64TrueTypeBase btcdRV64TrueType.size ∧
      Mapped btcdRV64TrueTypeBase btcdRV64TrueType m)
    (makes : GoType.Makes p lib H e) (deep : e ≤ a.depth) (left : H.charge 1 ≤ H.room s.mem) :
    Served p lib (Pushed p H a c main d bit (spent + H.charge 1) m) s := by
  have held := frame.place.held
  have lined := frame.place.aligned
  have top := frame.top
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have ex := frame.code _ opcode
  have env := verdict.paused.env
  have image := (env.code _ opcode).2
  have step := verdict.paused.step
  have off : ∀ i, i < 24 → a.Off (StackPush.slot main d + word i) := fun i hi =>
    (keep.2 i hi).away
  have raise {k : Nat} {heap : Memory} (h : a.Step H k m heap) (le : k ≤ spent + H.charge 1) :
      a.Step H (spent + H.charge 1) m heap :=
    ⟨⟨h.grown.live, by have := h.grown.room; omega⟩, h.kept⟩
  rcases verdict.site with ⟨pc, result, -, engine⟩ | ⟨pc, -, rfl⟩
  swap
  · obtain ⟨t, path, done⟩ := publishEmpty frame env verdict.paused.slots
      (room.after start.engine step) off (raise step (by omega)) pc verdict.stack verdict.thread
    exact .code path (.done done)
  have read : Span p.readable c.vm 440 := env.engine.mono fun _ h => h.read
  cases bit with
  | false =>
    refine .block (from_pc pc (testFalse (r := s.regs) image ex read lined.2.2 engine result
      env.route.2)) fun t ⟨tpc, tsp, tg, tvm, tlen, tmem⟩ => ?_
    refine .block (from_pc tpc (sigFalseWith (r := t.regs) (tmem ▸ image) ex read lined.2.2 tvm
      tlen (by
        have eq := env.flags.2
        rw [tmem]
        exact eq) (flagWord_nullFail flags))) fun u ⟨upc, usp, ug, uvm, uptr, ulen, umem⟩ => ?_
    have same : u.mem = s.mem := umem.trans tmem
    obtain ⟨v, path, done⟩ := publish (bit := false) (m := m) (s := u) frame (same ▸ env)
      (same ▸ verdict.paused.slots) (same ▸ room.after start.engine step) off
      (same ▸ raise step (by omega)) upc (usp.trans (tsp.trans verdict.stack))
      (ug.trans (tg.trans verdict.thread)) uvm ulen uptr
    exact .code path (.done done)
  | true =>
    have tramp : (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline) ∈ texts := by
      simp [texts]
    have object : (btcdRV64NewObjectBase, btcdRV64NewObject) ∈ texts := by simp [texts]
    refine .block (from_pc pc (testTrue (r := s.regs) image ex result))
      fun t ⟨tpc, tsp, tg, tmem⟩ => ?_
    refine .block (from_pc tpc (proofObject (r := t.regs) (tmem ▸ image) ex
      (tmem ▸ (env.code _ tramp).2) (frame.code _ tramp)))
      fun u ⟨upc, ulink, usp, ug, uarg, umem⟩ => ?_
    have same : u.mem = s.mem := umem.trans tmem
    have sp : u.regs 2 = a.sp := usp.trans (tsp.trans verdict.stack)
    have go : u.regs 27 = c.thread := ug.trans (tg.trans verdict.thread)
    have area : GoFrame p H a c.thread (a.Input p H s.mem) s.mem s.mem := {
      held := held
      aligned := lined.1
      used := env.used
      guard := ⟨lined.2.1, env.guard.mono fun _ h => h.read, env.guard⟩
      bound := env.bound
      off := fun _ h => h.away
      same := fun _ _ => rfl
      safe := fun _ h => h.safe }
    have enter : GoEnter p H e 16 btcdRV64NewObjectBase btcdRV64NewObject
        (a.Input p H s.mem) s.mem u := {
      pc := upc
      loaded := same ▸ (env.code _ object).2
      even := by rw [ulink]; decide
      frame := by rw [sp, go, same]; exact area.enter deep (by omega) }
    refine (makes .one _ _ u enter uarg (by
        rw [same]
        exact fun i hi => (step.byte (type.1.2 i hi)).trans (type.2 i hi))
      (type.1.mono fun _ h => h.read) (by rw [same]; exact left)).run
      fun v ⟨⟨vpc, vsp, vg⟩, _, vread, vwrite, free, live, zero, made⟩ => ?_
    rw [ulink] at vpc
    rw [sp] at vsp made
    rw [go] at vg
    rw [same] at free made
    have free0 : ¬H.live s.mem (v.regs 10) := by
      have := free 0 (by decide)
      rwa [show v.regs 10 + word 0 = v.regs 10 from BitVec.add_zero _] at this
    have live0 : H.live v.mem (v.regs 10) := by
      have := live 0 (by decide)
      rwa [show v.regs 10 + word 0 = v.regs 10 from BitVec.add_zero _] at this
    -- The effect on the bytes in use at the verdict.
    have carry {heap : Memory} (h : GoEffect p writerAssert H a.sp [(a.sp + 8, 8)] (H.charge 1)
        s.mem heap) :
        a.Step H (H.charge 1) s.mem heap ∧ Quiet a.sp s.mem heap := by
      refine ⟨⟨h.grown, fun x safe away => h.kept x safe fun r mem => ?_⟩,
        fun at_ mem i hi => ?_⟩
      · obtain rfl := List.mem_singleton.mp mem
        exact held.off_high (off := 8) away (by omega)
      simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at mem
      refine h.kept _ (env.used.area.2 _ (by omega)) fun r one => ?_
      obtain rfl := List.mem_singleton.mp one
      change 8 ≤ (a.sp + word (at_ + i) - (a.sp + word 8)).toNat
      simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have paused := verdict.paused.after frame (carry made).1 (carry made).2
    have apart : DisjointRead (v.regs 10) 1 (a.sp + 1096) 8 := by
      intro i hi
      by_contra! inside
      have eq : a.sp + 1096 + BitVec.ofNat 64 i = v.regs 10 := by
        have zero : a.sp + 1096 + BitVec.ofNat 64 i - v.regs 10 = 0 :=
          BitVec.eq_of_toNat_eq (by simpa using inside)
        exact sub_eq_zero.mp zero
      refine free0 (eq ▸ ?_)
      have := (env.used.area.2 (1096 + i) (by omega)).live
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    have wide := (held.base held.write).1
    have align : (a.sp + 1096).toNat % 8 = 0 := by
      have := lined.1
      change (a.sp + BitVec.ofNat 64 1096).toNat % 8 = 0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine .block (from_pc vpc (proofByte (r := v.regs) (paused.env.code _ opcode).2 ex
      (Deletion.codeApart vwrite ex.2) ⟨Nat.mod_one _, vwrite⟩
      (by rw [vsp]; exact ⟨align, held.high (off := 1096) held.read (by omega)⟩)
      (by rw [vsp]; exact apart))) fun w ⟨wpc, wsp, wg, wptr, wlen, wvm, wmem⟩ => ?_
    have writes : Changes [(v.regs 10, 1)] v.mem w.mem := by
      rw [wmem]
      exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
    have whole := made.fresh free writes
    have last := verdict.paused.after frame (carry whole).1 (carry whole).2
    have spare := GoHeap.free_spare free writes
    have view := (H.view v.mem w.mem fun x mine => spare x (H.self s.mem x mine)).1
    obtain ⟨x, path, done⟩ := publish (bit := true) (m := m) (s := w) frame last.env last.slots
      (room.after start.engine last.step) off last.step wpc (wsp.trans vsp) (wg.trans vg)
      (by rw [wvm, vsp]; exact paused.slots.engine) wlen (by
        rw [wptr, view, wmem]
        refine ⟨vread, ?_, fun old => free0 (step.grown.live _ old), live0⟩
        simp [storeLE])
    exact .code path (.done done)

end BtcLean.Impl.ISA.RV64.OpCheckSig
