import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.GoTable
import BtcLean.Impl.ISA.RV64.GoType
import BtcLean.Impl.ISA.RV64.MultisigBlock

/-!
  # Memory from the runtime for btcd's RV64 opcodeCheckMultiSig

  The opcode asks `makeslice` for its key table and for its signature table. It
  asks `newobject` for a record of each signature and for the byte 1, and it asks
  `convT` for the object of a script error.

  Checked claims:
  * The first two calls return memory of the opcode's own.
  * All three keep every fact that holds between two steps.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp link : Word} {depth d ops cost l n : Nat} {c : Call} {cur : SigParse.Cursor} {index e : Nat}
  {flags : Script.Flags} {script : List UInt8} {start : Memory} {s : State} {el : Element}
  {w : List (Nat × Word)} {post : State → Prop}

/-- The two parts of the allocator that the opcode enters. -/
theorem Env.maker (env : Env p S V I c cur index flags script start) :
    Linked p I start (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline) ∧
      Linked p I start (btcdRV64MakeSliceBase, btcdRV64MakeSlice) := by
  constructor <;> refine env.text _ ?_ <;>
    simp [texts, BaseVerify.texts, Legacy.texts, Clone.texts]

/-- The opcode receives a table with `n` rows. -/
theorem Paused.table (h : Paused p H I sp depth c start d ops cost w s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (tables : MakesTables p lib H)
    (inner : FrameWords.Inner w 8 648 = true)
    (known : el ∈ elements) (desc : Constant p I start (el.base, el.image))
    (pc : s.pc = btcdRV64MakeSliceTrampolineBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (type : s.regs 10 = el.base) (size : s.regs 11 = word l ∧ s.regs 12 = word n) (le : l ≤ n)
    (small : n < 2 ^ 63) (room : cost + H.charge (el.width * n) ≤ H.room start)
    (next : ∀ r heap, r 2 = sp → r 27 = c.thread →
      Paused p H I sp depth c start d ops (cost + H.charge (el.width * n)) w heap →
      Block p H I sp c.vm depth (r 10) (el.width * n) heap →
      (∀ i, i < el.width * n → ¬H.live s.mem (r 10 + word i)) →
      GoSpent H sp [] (H.charge (el.width * n)) s.mem heap →
      Served p lib post ⟨link, r, heap⟩) : Served p lib post s := by
  have used := h.grown.room
  refine tables.reserve (env.maker.1.now h.frame) env.maker.1.1 (env.maker.2.now h.frame) known
    (h.frame.mapped desc.2.1 desc.2.2) desc.1 pc back even type size le small (by omega)
    fun ⟨_, r, heap⟩ ⟨pc', sp', g', read, write, fresh, live, grown, kept⟩ lined => ?_
  dsimp only at pc' sp' g' read write fresh live grown kept lined
  rw [stack] at kept
  obtain ⟨paused, spent⟩ := h.allocated frame inner grown kept
  rw [pc', back]
  exact next r heap (sp'.trans stack) (g'.trans thread) paused
    (h.fresh read write fresh live lined) fresh spent

/-- The two parts of the allocator for one object. -/
theorem Env.object (env : Env p S V I c cur index flags script start) :
    Linked p I start (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline) ∧
      Linked p I start (btcdRV64NewObjectBase, btcdRV64NewObject) := by
  constructor <;> refine env.text _ ?_ <;> simp [texts, BaseVerify.texts, Legacy.texts]

/-- The opcode receives a zero object. -/
theorem Paused.object (h : Paused p H I sp depth c start d ops cost w s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (makes : GoType.Makes p lib H e)
    (inner : FrameWords.Inner w 16 648 = true) (k : GoType)
    (desc : Constant p I start (k.base, k.image))
    (pc : s.pc = btcdRV64NewObjectTrampolineBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (type : s.regs 10 = k.base) (room : cost + H.charge k.size ≤ H.room start)
    (next : ∀ r heap, r 2 = sp → r 27 = c.thread →
      Paused p H I sp depth c start d ops (cost + H.charge k.size) w heap →
      Span p.readable (r 10) k.size → Span p.writable (r 10) k.size →
      (k.size % 8 = 0 → (r 10).toNat % 8 = 0) →
      (∀ i, i < k.size → ¬H.live s.mem (r 10 + word i)) →
      (∀ i, i < k.size → H.live heap (r 10 + word i)) →
      (∀ i, i < k.size → heap (r 10 + word i) = 0) →
      GoSpent H sp [(sp + word 8, 8)] (H.charge k.size) s.mem heap →
      Served p lib post ⟨link, r, heap⟩) : Served p lib post s := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc back stack thread type next
  subst pc
  have used := h.grown.room
  refine .block (GoType.jump (r := r) (env.object.1.now h.frame) env.object.1.1)
    fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, a1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 a1 mem1
  subst pc1 mem1
  have enter : GoEnter p H e 16 btcdRV64NewObjectBase btcdRV64NewObject I start
      ⟨btcdRV64NewObjectBase, r1, m1⟩ := {
    pc := rfl
    loaded := env.object.2.now h.frame
    even := by dsimp only; rw [link1, back]; exact even
    frame := by
      change GoFrame p H ⟨r1 2, e, 16⟩ (r1 27) I start m1
      rw [sp1, stack, g1, thread]
      exact h.frame.enter frame.deep.2 (show 16 ≤ 648 by decide) }
  refine (makes k I start _ enter (a1.trans type) (h.frame.mapped desc.2.1 desc.2.2) desc.1
    (by dsimp only; omega)).run
    fun ⟨_, r2, m2⟩ ⟨came, align, read, write, free, live, zero, effect⟩ => ?_
  obtain ⟨pc2, sp2, g2⟩ := came
  dsimp only at pc2 sp2 g2 align read write free live zero effect
  rw [sp1, stack] at effect
  have spent : GoSpent H sp [(sp + word 8, 8)] (H.charge k.size) m1 m2 :=
    ⟨effect.grown, effect.kept⟩
  have paused := h.call (n := 8) (rs := []) frame spent inner (by decide)
    (fun _ no => by cases no) (fun _ _ _ no => by cases no) fun _ no => by cases no
  rw [pc2, link1, back]
  exact next r2 m2 (sp2.trans (sp1.trans stack)) (g2.trans (g1.trans thread)) paused read write
    align free live zero spent

/-- The two parts of the conversion of a script error, and its type. -/
theorem Env.converter (env : Env p S V I c cur index flags script start) :
    Linked p I start (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline) ∧
      Linked p I start (btcdRV64ConvTBase, btcdRV64ConvT) ∧
      Constant p I start (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType) := by
  refine ⟨env.text _ ?_, env.text _ ?_, env.data _ ?_⟩ <;>
    simp [texts, datas, SigParse.texts, SigParse.data]

/-- The opcode receives the object of the script error that its frame holds at
offset 576. -/
theorem Paused.box (h : Paused p H I sp depth c start d ops cost w s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (boxes : Boxes p lib H)
    (inner : FrameWords.Inner w 24 648 = true)
    (pc : s.pc = btcdRV64ConvTTrampolineBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (type : s.regs 10 = btcdRV64ScriptErrorTypeBase) (value : s.regs 11 = sp + 576)
    (room : cost + H.charge 24 ≤ H.room start)
    (next : ∀ r heap, r 2 = sp → r 27 = c.thread →
      Paused p H I sp depth c start d ops (cost + H.charge 24) w heap →
      Served p lib post ⟨link, r, heap⟩) : Served p lib post s := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc back stack thread type value next
  subst pc
  have used := h.grown.room
  have jump : CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTBase ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.mem = m) := by
    have ex := env.converter.1.1
    have mapped := env.converter.1.now h.frame
    rv_block mapped
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine .block jump fun ⟨_, r1, m1⟩ ⟨pc1, link1, sp1, g1, a1, b1, mem1⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 a1 b1 mem1
  subst pc1 mem1
  have desc := env.converter.2.2
  have lined : sp.toNat % 8 = 0 := h.frame.aligned
  have span : Span p.readable (sp + word 576) 24 :=
    h.frame.held.high h.frame.held.read (show 576 + 24 ≤ 648 by decide)
  have call : BoxCall p ⟨btcdRV64ConvTBase, r1, m1⟩ := {
    pc := rfl
    loaded := env.converter.2.1.now h.frame
    even := by dsimp only; rw [link1, back]; exact even
    type := ⟨a1.trans type, h.frame.mapped desc.2.1 desc.2.2⟩
    read := desc.1
    value := by
      dsimp only
      rw [b1, value]
      refine ⟨?_, span⟩
      rw [BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega }
  refine boxes.enter call (by
    have := h.frame.held.deep
    dsimp only at this ⊢
    rw [sp1, stack]
    omega) (by dsimp only; omega)
    fun ⟨_, r2, m2⟩ pc2 ⟨sp2, g2, _, _, _, _, grown, kept⟩ => ?_
  dsimp only at pc2 sp2 g2 grown kept
  rw [sp1, stack] at kept
  have spent : GoSpent H sp [(sp + word 8, 16)] (H.charge 24) m1 m2 :=
    ⟨grown, fun x safe off => kept x safe (off _ (.head _))⟩
  have paused := h.call (n := 16) (rs := []) frame spent inner (by decide)
    (fun _ no => by cases no) (fun _ _ _ no => by cases no) fun _ no => by cases no
  rw [pc2, link1, back]
  exact next r2 m2 (sp2.trans (sp1.trans stack)) (g2.trans (g1.trans thread)) paused

end BtcLean.Impl.ISA.RV64.Multisig
