import BtcLean.Impl.ISA.X86.ParseFailure

/-!
  # Checked x86-64 parser error return

  A malformed token reaches both runtime helpers inside Next.
  The parser reads the resulting interface from its receiver and
  returns that pair of words through the caller's link.

  Checked claims:
  * The parser reaches a failed read after a checked prefix. The live
    receiver binds the failing index to the signed machine cursor.
  * The linked parser and tokenizer return the boxed error selected
    by that failure with their saved caller state intact.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra bp fs obj : Word}
  {bytes : List UInt8} {protect : Word → Prop} {respond : State → Option State} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Saved caller words between the end of the receiver and the end
of the enclosing constructor frame miss the tokenizer's local writes. -/
theorem callerAway (sp : Word) {off : Word} (low : 200 ≤ off.toNat) (bound : off.toNat ≤ 512) :
    (Next.writes sp (sp + 112)).Away (sp + off) 8 := by
  have localArea : Next.frame sp - 8 = sp + (-120) := by
    simp only [Next.frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have spill : Next.frame sp + 120 = sp + 8 := by
    simp only [Next.frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  unfold Footprint.Away Next.writes
  dsimp only
  rw [localArea, spill]
  refine ⟨DisjointRead.atOffsets _ ?_, DisjointRead.atOffsets _ ?_, DisjointRead.atOffsets _ ?_⟩
  all_goals
    intro i
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceNeg,
      BitVec.ofNat_eq_ofNat]
    omega

/-- After a false Next result the parser restores RBP and returns
both words of the non-nil interface, leaving memory unchanged. -/
theorem returnError (mapped : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses m)
    (layout : Layout p sp) (stack : r 4 = sp + 8) (done : r 0 = 0)
    (saved : readLE m (sp + 224) 8 = bp)
    (link : readLE m (sp + 232) 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (err : HasError m (sp + 112) btcdAMD64ErrorITabBase obj) :
    RunToRet (some p) ⟨btcdAMD64CheckScriptParsesBase + 328, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 240 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 3 = obj ∧ t.mem = m) := by
  obtain ⟨itab, _, payload⟩ := err
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at itab payload
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64CheckScriptParsesBase
        btcdAMD64CheckScriptParses.size) :=
    Need.some.mpr layout.parser
  x86_block mapped
  rw [done, ite_eq_right (by decide)]
  x86_block mapped
  simp only [stack, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  iterate 4 refine ⟨Spend.xSlot layout.read (by decide), ?_⟩
  have target : (readLE m (sp + 232) 8).toNat < 2 ^ 47 := by rwa [link]
  exact ⟨target, link, rfl, saved, itab, payload⟩

/-- The failed cursor identifies the linked tokenizer, its script view
and both mapped images. The parser returns the boxed error after the
actual string and conversion calls. -/
theorem returns_malformed_at (access : CompleteAccess p sp (r 14) (r 3) bytes)
    (support : ErrorSupport p protect m sp)
    (stack : r 4 = sp + 232) (version : r 0 = 0) (size : r 1 = word bytes.length)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (sp + 232) 8).toNat < 2 ^ 47)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 3 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 7).toNat)
    (limit : (r 7).toNat < 2 ^ 63) (invalid : ¬Spend.Parses bytes)
    (runtime : Next.ErrorRuntime respond protect (Next.ErrorReadable p)
      ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩ (Next.frame sp) (sp - 8) (r 14) fs) :
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State) (entry : Memory),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      CheckedTrace p ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩ active ∧
      AtNext sp (readLE m (sp + 232) 8) (r 5) (r 14) fs (r 3) bytes i active ∧
      CompleteFrame sp m active.mem ∧ FailedAt active.mem (r 3) bytes[i] i bytes.length why ∧
      CheckedTrace p active s ∧
      s.mem = store64 entry (Next.frame sp - 8) (Next.afterConcat why) ∧
      Next.ConcatArgs entry (Next.frame sp) (sp - 8) (r 14) 0 0 bytes[i] why s.regs ∧
      Next.ViaError p respond why s u ∧
      Returns p u (fun t => t.pc = readLE m (sp + 232) 8 ∧ t.regs 4 = sp + 240 ∧
        t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
        t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 0 ≠ 0 ∧
        (Next.writes sp (sp + 112)).Preserves protect active.mem t.mem ∧
        PackedError protect (Next.ErrorReadable p) t.mem (t.regs 3)
          (message s.mem (Next.strings s.regs))) := by
  obtain ⟨initial, path, first, capacity, started⟩ :=
    startLoop (f := f) (fs := fs) access support.parser.1 support.layout.code.1 stack
      version size lo hi room disabled contents live
  obtain ⟨_, ⟨pc, args, flags, heap, tls⟩, prefixPath, kept, cap, i, index, ready, failed⟩ :=
    reach_failure access bound fits limit 0 initial first capacity (by simpa using invalid)
  have dest : pc = btcdAMD64NextBase := ready.1
  have seg : tls = fs := ready.2.2.2.2.2.1
  subst pc tls
  have run := path.trans prefixPath
  have h := pushAccess access ready cap index bound fits limit
  have active := ready
  obtain ⟨_, link, top, _, thread, _, low, high, tok, parser, _, _, caller, saved, _⟩ := ready
  dsimp only at link top thread low high tok parser caller saved
  have layout : Next.ErrorLayout protect (Next.ErrorReadable p) heap (args 4) (args 0) := by
    rw [top, tok]
    exact support.after access run (started.trans kept)
  have helpers : Next.ErrorRuntime respond protect (Next.ErrorReadable p)
      ⟨btcdAMD64NextBase, args, flags, heap, fs⟩
        (Next.frame (args 4)) (args 4 - 8) (args 14) fs := by
    rw [top, thread]
    intro s tail
    exact runtime s ((Through.native (CheckedTrace.reaches run)).trans tail)
  obtain ⟨why, s, entry, cur, cc, out, reason, trace, pushed, actual, calls,
    before, ⟨q, rs, fl, result, seg⟩, tail, _, ret, back, rsp, _, g, base, l, u, no,
    preserved, _, obj, err, boxed⟩ :=
    Next.checked_failed_read h (by rw [top]; exact support.access _) layout helpers failed
  dsimp only at back rsp g base l u no preserved err boxed
  rw [top, thread] at actual
  rw [top] at pushed rsp
  rw [top, tok] at preserved
  rw [tok] at err
  rw [top, link] at back
  subst q seg
  have code : Mapped btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses result :=
    Footprint.Image.after ⟨parser, support.parser.2⟩ preserved
  have bpRead : Span protect (sp + 224) 8 := by simpa using support.caller.field 0 8 (by decide)
  have raRead : Span protect (sp + 232) 8 := by
    simpa [BitVec.add_assoc] using support.caller.field 8 8 (by decide)
  have bpEq := (preserved _ _ bpRead (callerAway sp (by decide) (by decide))).trans caller
  have raEq := (preserved _ _ raRead (callerAway sp (by decide) (by decide))).trans saved
  obtain ⟨pre, t, finish, dec, last, addr, stack', bp', tg, base, ll, uu, itab, value, mem⟩ :=
    returnError (f := fl) (fs := fs) code access.layout rsp no bpEq raEq canonical err
  refine ⟨i, index, why, _, s, _, entry, failed, run, active, started.trans kept, reason, trace,
    pushed, actual, calls, pre, t, (tail.tail ret).trans finish, dec, last, addr, stack', bp',
    tg.trans (g.trans thread), base, ll.trans (l.trans low), uu.trans (u.trans high),
    itab, by rw [itab]; exact err.2.1, ?_, ?_⟩
  · rw [mem]
    exact preserved
  · rw [mem, value]
    exact boxed

/-- The linked parser reaches a malformed token, takes exactly the two
specified runtime responses and returns the resulting boxed error. -/
theorem returns_malformed (access : CompleteAccess p sp (r 14) (r 3) bytes)
    (support : ErrorSupport p protect m sp)
    (stack : r 4 = sp + 232) (version : r 0 = 0) (size : r 1 = word bytes.length)
    (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (sp + 232) 8).toNat < 2 ^ 47)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 3 + word i) = bytes[i].toBitVec)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 7).toNat)
    (limit : (r 7).toNat < 2 ^ 63) (invalid : ¬Spend.Parses bytes)
    (runtime : Next.ErrorRuntime respond protect (Next.ErrorReadable p)
      ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩ (Next.frame sp) (sp - 8) (r 14) fs) :
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State) (entry : Memory),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      CheckedTrace p ⟨btcdAMD64CheckScriptParsesBase, r, f, m, fs⟩ active ∧
      CompleteFrame sp m active.mem ∧ FailedAt active.mem (r 3) bytes[i] i bytes.length why ∧
      CheckedTrace p active s ∧
      s.mem = store64 entry (Next.frame sp - 8) (Next.afterConcat why) ∧
      Next.ConcatArgs entry (Next.frame sp) (sp - 8) (r 14) 0 0 bytes[i] why s.regs ∧
      Next.ViaError p respond why s u ∧
      Returns p u (fun t => t.pc = readLE m (sp + 232) 8 ∧ t.regs 4 = sp + 240 ∧
        t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
        t.regs 0 = btcdAMD64ErrorITabBase ∧ t.regs 0 ≠ 0 ∧
        (Next.writes sp (sp + 112)).Preserves protect active.mem t.mem ∧
        PackedError protect (Next.ErrorReadable p) t.mem (t.regs 3)
          (message s.mem (Next.strings s.regs))) := by
  obtain ⟨i, index, why, active, s, u, entry, bad, path, _, result⟩ :=
    returns_malformed_at access support stack version size lo hi canonical room disabled
      contents live bound fits limit invalid runtime
  exact ⟨i, index, why, active, s, u, entry, bad, path, result⟩

end BtcLean.Impl.ISA.X86.Parse
