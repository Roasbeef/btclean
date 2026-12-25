import BtcLean.Impl.ISA.RV64.ExecutePushPost

/-!
  # RV64 Step from a checked read through a bounded push

  A represented direct or prefixed push selects the data branch.
  The layout here uses the dispatcher's stack pointer as its base.
  The opcode frame is 104 bytes above it and Step is 176 bytes above it.

  Checked claims:
  * A leading OP_0 follows its measured dispatch and stores the nil slice.
  * The independent token determines the slice passed through the
    linked opcode and dispatch calls.
  * Both checked returns deliver nil, with one new stack item, the
    original payload bytes and all prior items preserved.
  * The cursor, ordinal, opcode index and charged count are visible
    on return at Step offset 214.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {main : Word} {d slots : Nat}

/-- The path from executeOpcode entry through dispatch and both
checked returns keeps the original token and its caller's counters. -/
def PushPath (p : Permissions) (m : Memory) (sp vm main g data : Word) (bytes : List UInt8)
    (d slots pos cap ordinal count : Nat) (token : Script.Token) (t : State) : Prop :=
  CheckedArrives p t (fun v =>
    PushDispatch t.mem (sp + 104) vm g data pos cap token v ∧
    Returns p v (fun u => u.pc = btcdRV64ExecuteOpcodeBase + 690 ∧
      u.regs 2 = sp + 104 ∧ u.regs 27 = g ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
      Returns p u (fun w =>
        AfterPush t.mem sp vm main g data d slots pos cap token w ∧
        PushPost w.mem (sp + 176) vm data bytes pos cap ordinal count token ∧
        (∀ i, i < 24 * d → w.mem (main + word i) = m (main + word i)) ∧
        (0 < token.data.length →
          Span p.readable (sliceBase data pos cap token.opcode) token.data.length))))

/-- The stack header is unchanged by the checked read, including
both nested link spills and the tokenizer writes. -/
theorem ReadEffects.header
    (effects : ReadEffects m heap bp vm) (layout : ReadLayout p bp vm g data bytes)
    (header : SliceAt m (vm + 288) main (word d) (word slots)) :
    SliceAt heap (vm + 288) main (word d) (word slots) := by
  have keep (off : Nat) (fits : off + 8 ≤ 440)
      (sep : DisjointRead (vm + 176) 88 (vm + word off) 8) :=
    effects.keep (layout.apart.field off 8 fits) (layout.link.field off 8 fits) sep
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at header ⊢
  erw [keep 288 (by decide) (DisjointRead.atOffsets _ (by decide)),
    keep 296 (by decide) (DisjointRead.atOffsets _ (by decide)),
    keep 304 (by decide) (DisjointRead.atOffsets _ (by decide))]
  exact header

/-- Every earlier stack item remains unchanged all the way from
Step entry, including during the nested call to Next. -/
theorem ReadEffects.items {u : State}
    (effects : ReadEffects m heap (sp + 176) vm)
    (done : AfterPush heap sp vm main g data d slots pos cap token u)
    (h : PushStack p sp vm main d slots)
    (items : DisjointRead (sp + 176) 296 main (24 * slots)) :
    ∀ i, i < 24 * d → u.mem (main + word i) = m (main + word i) := by
  obtain ⟨_, _, _, _, _, _, _, _, prior, _⟩ := done
  have link : Apart (Next.frame (sp + 176)) main (24 * slots) := by
    rw [Next.frame, BitVec.add_assoc]
    exact h.separate.storeField 72 8 (by decide)
  intro i hi
  have fits : i + 1 ≤ 24 * slots := by have := h.space; omega
  have same := effects.keep (items.field _ _ fits) (link.field _ _ fits)
    ((h.away.storeField 176 88 (by decide)).field _ _ fits)
  rw [readByte, readByte] at same
  rw [prior i hi]
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- With the tokenizer and opcode checks complete, either measured
dispatch return supplies the same slot and frame guarantees. -/
theorem ReadPath.pushBy
    (path : ReadPath p (sp + 176) vm g data bytes pos cap ordinal count token rest s t)
    (layout : ReadLayout p (sp + 176) vm g data bytes) (inside : pos < bytes.length)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (h : PushStack p sp vm main d slots)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode s.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode s.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (guard : DisjointRead vm 440 (g + 16) 8) (outside : DisjointRead sp 208 (g + 16) 8)
    (room : (readLE s.mem (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (frame : DisjointRead sp 208 data bytes.length)
    (engine : DisjointRead vm 440 data bytes.length)
    (array : DisjointRead main (24 * slots) data bytes.length)
    (items : DisjointRead (sp + 176) 296 main (24 * slots))
    (header : SliceAt s.mem (vm + 288) main (word d) (word slots))
    (context : readLE s.mem (vm + 424) 8 = 0) (depth : readLE s.mem (vm + 360) 8 = 0)
    (minimal : readLE s.mem (vm + 312) 1 = 0)
    (resume : ∀ {v : State}, PushDispatch t.mem (sp + 104) vm g data pos cap token v →
      Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode v.mem →
      Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode v.mem →
      (readLE t.mem (g + 16) 8).toNat < (sp + 104).toNat →
      readLE t.mem btcdRV64Barrier 4 = 0 →
      SliceAt t.mem (vm + 288) main (word d) (word slots) →
      DisjointRead sp 208 (sliceBase data pos cap token.opcode) token.data.length →
      DisjointRead (vm + 296) 8 (sliceBase data pos cap token.opcode) token.data.length →
      DisjointRead (StackPush.slot main d) 24 (sliceBase data pos cap token.opcode)
        token.data.length →
      Returns p v (fun u => u.pc = btcdRV64ExecuteOpcodeBase + 690 ∧
        u.regs 2 = sp + 104 ∧ u.regs 27 = g ∧ u.regs 10 = 0 ∧ u.regs 11 = 0 ∧
        Returns p u (AfterPush t.mem sp vm main g data d slots pos cap token)))
    (hi : token.opcode.toNat ≤ 78)
    (bounded : token.data.length ≤ 520) :
    PushPath p s.mem sp vm main g data bytes d slots pos cap ordinal count token t := by
  have link : Apart (Next.frame (sp + 176)) (g + 16) 8 := by
    rw [Next.frame, BitVec.add_assoc]
    exact outside.storeField 72 8 (by decide)
  have high : (readLE s.mem (g + 16) 8).toNat < (sp + 176).toNat := by
    have bound := h.write.1
    rw [BitVec.toNat_add] at room ⊢
    change _ < (sp.toNat + 104) % 2 ^ 64 at room
    change _ < (sp.toNat + 176) % 2 ^ 64
    omega
  have write := h.write.field 104 104 (by decide)
  have align := (Spend.rvSlot (off := 104) (n := 8) h.write h.align
    (by decide) (by decide) (by decide)).1
  obtain ⟨v, trace, req⟩ :=
    path.dispatch layout inside fits limit parsed code method (pushCodeApart write method)
      write align (by rw [BitVec.add_assoc]; rfl) high guard link
      (h.clear.storeField 104 104 (by decide)) table (records.storeField 104 104 (by decide))
      (frame.storeField 104 104 (by decide)) context depth minimal (hi.trans (by decide)) bounded
  have sep := path.payloadApart layout inside fits limit parsed frame
  have away := path.payloadApart layout inside fits limit parsed
    (engine.storeField 296 8 (by decide))
  have space := h.space
  have slot := path.payloadApart layout inside fits limit parsed
    (array.storeField (24 * d) 24 (by omega))
  have full := path.trace.trans trace
  have readable : 0 < token.data.length →
      Span p.readable (sliceBase data pos cap token.opcode) token.data.length := by
    intro positive
    obtain ⟨_, _, _, _, _, access, _⟩ := path.payload layout inside fits limit parsed positive
    obtain ⟨_, _, _, _, _, _, _, _, _, _, call, _⟩ := path
    obtain ⟨_, _, _, _, _, _, ptr, _⟩ := call
    rw [← ptr]
    exact access
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, post⟩ := path
  have off := post.2.1.2.2.1.disabled
  have effects := post.2.2.2.2.2.2.2.2.2.2
  have now := effects.header layout header
  have kept := effects.keep layout.guardAway link (guard.storeField 176 88 (by decide))
  have image := CheckedTrace.mapped full mapped ex.2
  have body := CheckedTrace.mapped full code method.2
  have enough : (readLE t.mem (g + 16) 8).toNat < (sp + 104).toNat := by
    rw [kept]
    exact room
  have reached := resume req image body enough off now sep away slot
  obtain ⟨a, u, run, ret, last, pc, top, g, nil, zero, b, w, tail, back, step, done⟩ := reached
  exact ⟨v, trace, req, a, u, run, ret, last, pc, top, g, nil, zero, b, w, tail, back, step, done,
    done.post post h frame engine array layout.apart items, effects.items done h items, readable⟩

/-- The checked tokenizer and opcode path appends the exact slice,
including OP_0 on an empty initial stack. -/
theorem ReadPath.pushInitial
    (path : ReadPath p (sp + 176) vm g data bytes pos cap ordinal count token rest s t)
    (layout : ReadLayout p (sp + 176) vm g data bytes) (inside : pos < bytes.length)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (h : PushStack p sp vm main d slots)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode s.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode s.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (guard : DisjointRead vm 440 (g + 16) 8) (outside : DisjointRead sp 208 (g + 16) 8)
    (room : (readLE s.mem (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (frame : DisjointRead sp 208 data bytes.length)
    (engine : DisjointRead vm 440 data bytes.length)
    (array : DisjointRead main (24 * slots) data bytes.length)
    (items : DisjointRead (sp + 176) 296 main (24 * slots))
    (header : SliceAt s.mem (vm + 288) main (word d) (word slots))
    (context : readLE s.mem (vm + 424) 8 = 0) (depth : readLE s.mem (vm + 360) 8 = 0)
    (minimal : readLE s.mem (vm + 312) 1 = 0)
    (lo : 1 ≤ token.opcode.toNat ∨
      d = 0 ∧ slots = 1003 ∧ token = ⟨0, []⟩ ∧ EmptyDispatch p)
    (hi : token.opcode.toNat ≤ 78)
    (bounded : token.data.length ≤ 520) :
    PushPath p s.mem sp vm main g data bytes d slots pos cap ordinal count token t := by
  apply path.pushBy layout inside fits limit parsed h code method mapped ex guard outside room
    table records frame engine array items header context depth minimal _ hi bounded
  intro v req image body enough off now sep away slot
  rcases lo with ordinary | zero
  · exact req.resume h image ex body method layout.guard outside enough table records off now
      ordinary hi sep away slot
  exact req.resumeInitial h image ex body method layout.guard outside enough table records off now
    (.inr zero) hi sep away slot

/-- After a successful Step read of any data push through PUSHDATA4
carrying at most 520 bytes, both linked calls return to Step with the
exact slice appended and no charge to the operation count. This
requires an active branch, MINIMALDATA off, a nil Taproot context,
a disabled write barrier and spare stack capacity. -/
theorem ReadPath.push
    (path : ReadPath p (sp + 176) vm g data bytes pos cap ordinal count token rest s t)
    (layout : ReadLayout p (sp + 176) vm g data bytes) (inside : pos < bytes.length)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest))
    (h : PushStack p sp vm main d slots)
    (code : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode s.mem)
    (method : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode s.mem)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (guard : DisjointRead vm 440 (g + 16) 8) (outside : DisjointRead sp 208 (g + 16) 8)
    (room : (readLE s.mem (g + 16) 8).toNat < (sp + 104).toNat)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (records : DisjointRead sp 208 btcdRV64OpcodesBase (256 * 32))
    (frame : DisjointRead sp 208 data bytes.length)
    (engine : DisjointRead vm 440 data bytes.length)
    (array : DisjointRead main (24 * slots) data bytes.length)
    (items : DisjointRead (sp + 176) 296 main (24 * slots))
    (header : SliceAt s.mem (vm + 288) main (word d) (word slots))
    (context : readLE s.mem (vm + 424) 8 = 0) (depth : readLE s.mem (vm + 360) 8 = 0)
    (minimal : readLE s.mem (vm + 312) 1 = 0)
    (lo : 1 ≤ token.opcode.toNat) (hi : token.opcode.toNat ≤ 78)
    (bounded : token.data.length ≤ 520) :
    PushPath p s.mem sp vm main g data bytes d slots pos cap ordinal count token t := by
  exact ReadPath.pushInitial path layout inside fits limit parsed h code method mapped ex guard
    outside room table records frame engine array items header context depth minimal (.inl lo)
    hi bounded

end BtcLean.Impl.ISA.RV64.Execute
