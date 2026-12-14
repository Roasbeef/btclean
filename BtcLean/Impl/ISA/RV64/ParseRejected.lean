import BtcLean.Impl.ISA.RV64.ParseFailure

/-!
  # Checked RV64 parser error return

  A malformed token leads to two runtime calls inside Next. Next
  returns false with a boxed error. The parser then reads both words
  of that error from its receiver and returns them unchanged.

  Checked claims:
  * A malformed script reaches the first failed cursor with the live
    tokenizer, then reaches the actual string and conversion calls.
  * The parser returns the same error through the original caller link,
    with the caller's stack pointer and goroutine restored.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra obj : Word}
  {bytes : List UInt8} {protect : Word → Prop} {respond : State → Option State}

private theorem linkAway (sp : Word) : (Next.writes sp (sp + 112)).Away sp 8 := by
  have spill : Next.frame sp + 112 = sp + 8 := by
    rw [Next.frame, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    unfold Next.writes Next.frame
    dsimp only
    rw [BitVec.add_comm sp, ← BitVec.sub_sub, BitVec.add_sub_cancel]
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    change 104 ≤ (2 ^ 64 - 18446744073709551512 + j % 2 ^ 64) % 2 ^ 64
    omega
  · change Apart (Next.frame sp + 112) sp 8
    rw [spill]
    simpa using (show Apart (sp + 8) (sp + 0) 8 from DisjointRead.atOffsets _ (by decide))
  · simpa [Next.writes] using (show DisjointRead (sp + 112) 88 (sp + 0) 8 from
      DisjointRead.atOffsets _ (by decide))

/-- After Next returns false, the linked parser returns both words
of the tokenizer's non-nil error through its saved caller link. -/
theorem returnError (mapped : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses m)
    (layout : Layout p sp) (stack : r 2 = sp) (done : r 10 = 0)
    (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (err : HasError m (sp + 112) btcdRV64ErrorITabBase obj) :
    RunToRet (some p) ⟨btcdRV64CheckScriptParsesBase + 298, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 224 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = obj ∧ t.mem = m) := by
  obtain ⟨itab, _, payload⟩ := err
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at itab payload
  have exec : Need (some p)
      (fun p => TextAccess p btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses.size) :=
    Need.some.mpr layout.parser
  rv_block mapped
  rw [done, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, link, even]
  iterate 2
    refine ⟨Spend.rvSlot layout.read layout.aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨⟨layout.aligned, by simpa using layout.read.field 0 8 (by decide)⟩,
    rfl, rfl, trivial, itab, payload, trivial⟩

/-- The first failed cursor identifies the linked tokenizer, its script
view and both mapped images. The parser returns the boxed error after
the actual string and conversion calls. -/
theorem returns_malformed_at (access : Readable p sp (r 27) (r 11) bytes)
    (support : ErrorSupport p protect m sp)
    (stack : r 2 = sp + 224) (version : r 10 = 0) (size : r 12 = word bytes.length)
    (even : r 1 &&& ~~~1 = r 1) (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 11 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 13).toNat)
    (limit : (r 13).toNat < 2 ^ 63) (invalid : ¬Spend.Parses bytes)
    (runtime : Next.ErrorRuntime respond protect p.readable
      ⟨btcdRV64CheckScriptParsesBase, r, m⟩ (Next.frame sp) (r 27)) :
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      CheckedTrace p ⟨btcdRV64CheckScriptParsesBase, r, m⟩ active ∧
      AtNext sp (r 1) (r 27) (r 11) bytes i active ∧
      Preserved sp m active.mem ∧ FailedAt active.mem (r 11) bytes[i] i bytes.length why ∧
      CheckedTrace p active s ∧
      Next.ConcatArgs s.mem (Next.frame sp) (r 27) bytes[i] why s.regs ∧
      Next.ViaError p respond why s u ∧
      Returns p u (fun t => t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 10 ≠ 0 ∧
        (Next.writes sp (sp + 112)).Preserves protect active.mem t.mem ∧
        PackedError protect p.readable t.mem (t.regs 11)
          (message s.mem (Next.strings s.regs))) := by
  obtain ⟨initial, entry, first, capacity, started⟩ :=
    startLoop access support.parser.1 support.layout.code.1 stack version size room disabled
      contents live
  obtain ⟨⟨pc, args, heap⟩, prefixPath, kept, cap, i, hi, ready, failed⟩ :=
    reach_failure access bound fits limit 0 initial first capacity (by simpa using invalid)
  have dest : pc = btcdRV64NextBase := ready.1
  subst pc
  have path := entry.trans prefixPath
  have h := pushAccess access ready cap hi bound fits limit
  have active := ready
  obtain ⟨_, link, top, thread, tok, parser, _, _, saved, _⟩ := ready
  dsimp only at link top thread tok parser saved
  have layout : Next.ErrorLayout protect p.readable heap (args 2) (args 10) := by
    rw [top, tok]
    exact support.after access path (started.trans kept)
  have helpers : Next.ErrorRuntime respond protect p.readable ⟨btcdRV64NextBase, args, heap⟩
      (Next.frame (args 2)) (args 27) := by
    rw [top, thread]
    intro s run
    exact runtime s ((Through.native (CheckedTrace.reaches path)).trans run)
  obtain ⟨why, s, cur, out, reason, trace, actual, calls, before, ⟨q, rs, result⟩, tail, _, ret,
    back, _, rsp, g, no, preserved, _, obj, err, boxed⟩ :=
    Next.checked_failed_read h (by rw [top]; exact support.access _) layout helpers failed
  dsimp only at back rsp g no preserved err boxed
  rw [top, thread] at actual
  rw [top, tok] at preserved
  rw [tok] at err
  rw [link] at back
  subst q
  have code : Mapped btcdRV64CheckScriptParsesBase btcdRV64CheckScriptParses result :=
    Footprint.Image.after ⟨parser, support.parser.2⟩ preserved
  have caller := (preserved _ _ support.link (linkAway sp)).trans saved
  obtain ⟨pre, t, run, dec, last, addr, stack', tg, itab, value, mem⟩ :=
    returnError code access.layout (rsp.trans top) no caller even err
  refine ⟨i, hi, why, _, s, _, failed, path, active, started.trans kept, reason, trace, actual,
    calls, pre, t, (tail.tail ret).trans run, dec, last, addr, stack'.trans stack.symm,
    tg.trans (g.trans thread), itab, by rw [itab]; exact err.2.1, ?_, ?_⟩
  · rw [mem]
    exact preserved
  · rw [mem, value]
    exact boxed

/-- The parser reaches a failed cursor, takes exactly the two error
responses and returns the boxed error and concatenated description
selected by the failed opcode. -/
theorem returns_malformed (access : Readable p sp (r 27) (r 11) bytes)
    (support : ErrorSupport p protect m sp)
    (stack : r 2 = sp + 224) (version : r 10 = 0) (size : r 12 = word bytes.length)
    (even : r 1 &&& ~~~1 = r 1) (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 11 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 13).toNat)
    (limit : (r 13).toNat < 2 ^ 63) (invalid : ¬Spend.Parses bytes)
    (runtime : Next.ErrorRuntime respond protect p.readable
      ⟨btcdRV64CheckScriptParsesBase, r, m⟩ (Next.frame sp) (r 27)) :
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      CheckedTrace p ⟨btcdRV64CheckScriptParsesBase, r, m⟩ active ∧
      Preserved sp m active.mem ∧ FailedAt active.mem (r 11) bytes[i] i bytes.length why ∧
      CheckedTrace p active s ∧
      Next.ConcatArgs s.mem (Next.frame sp) (r 27) bytes[i] why s.regs ∧
      Next.ViaError p respond why s u ∧
      Returns p u (fun t => t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 10 ≠ 0 ∧
        (Next.writes sp (sp + 112)).Preserves protect active.mem t.mem ∧
        PackedError protect p.readable t.mem (t.regs 11)
          (message s.mem (Next.strings s.regs))) := by
  obtain ⟨i, hi, why, active, s, u, bad, path, _, result⟩ :=
    returns_malformed_at access support stack version size even room disabled contents live
      bound fits limit invalid runtime
  exact ⟨i, hi, why, active, s, u, bad, path, result⟩

end BtcLean.Impl.ISA.RV64.Parse
