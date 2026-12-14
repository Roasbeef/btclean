import BtcLean.Impl.ISA.X86.VerifySplitStack

/-!
  # Passing an occupied stack to the x86-64 locking interpreter

  Follow the successful return at +324 through the branch with P2SH
  clear and the argument stores starting at +408. The CALL that
  pushes +523 passes the existing main vector to EvalScript.

  Checked claims:
  * The second interpreter receives scriptPubKey and the actual
    copied data from the first interpreter, with its capacity intact.
  * The verifier preserves the protected caller fields and backup.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

private theorem above {out : Memory} (frame : Framed m out sp 1920)
    (off : Word) (k : Nat) (lo : 1920 ≤ off.toNat) (hi : off.toNat + k ≤ 2632) :
    readLE out (sp + off) k = readLE m (sp + off) k := by
  apply frame
  intro i h
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The branch with flags clear passes both bounds of the main
stack independently of its depth and allocation capacity. The
caller's writes are confined to the verifier frame. -/
theorem Unlocked.passHeaders {last limit : Word}
    (h : Unlocked live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m t)
    (ctx : Context p m bias sp fs (r 9) canary) (off : r 1 = 0)
    (pc : t.pc = bias + coreAMD64VerifyScriptBase + 324)
    (yes : t.regs 0 = 1) (top : t.regs 4 = sp + 1856) (bp : t.regs 5 = sp + 2624)
    (header : Output.Header t.mem (sp + 1984) fresh last limit)
    (backup : Output.Header t.mem (sp + 2016) 0 0 0)
    (text : Mapped (bias + coreAMD64VerifyScriptBase) part t.mem) :
    CheckedArrives p t (fun v =>
      EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 v ∧
      Unlocked live (bias + coreAMD64VerifyScriptBase) sp low fs canary r m v ∧
      (readLE v.mem (sp + 1896#64) 4).truncate 32 = 0 ∧
      Output.Header v.mem (sp + 2016) 0 0 0 ∧ Output.Header v.mem (sp + 1984) fresh last limit ∧
      Framed t.mem v.mem sp 2568) := by
  obtain ⟨thread, err, saved, inputs, selected, main, keeps⟩ := h
  have zero : (readLE t.mem (sp + 1960#64) 4).truncate 32 = 0 := by
    rw [inputs.2.2.2.1, off]
    rfl
  have first := skipBackup (f := t.flags) (fs := fs) text (stackPrefix ctx.safe (by decide))
    ctx.read ctx.write top bp yes zero ctx.exec
  have state : (⟨bias + coreAMD64VerifyScriptBase + 324,
      t.regs, t.flags, t.mem, fs⟩ : State) = t := by rw [← pc, ← thread]
  rw [state] at first
  obtain ⟨valid, ⟨loc, regs, fl, heap, seg⟩, go, dest, tls, cur, stores, clear⟩ := first
  dsimp only at dest tls cur stores clear
  subst loc seg
  rw [err] at cur
  have args : Inputs heap sp r := by
    simp (disch := decide) only [Inputs, above stores]
    exact inputs
  have front := VectorFrame.header stores
    (by
      simpa using DisjointRead.atOffsets sp (dst := 0#64) (src := 1984)
        (width := 1920) (count := 24) (by decide)) header
  have back := VectorFrame.header stores
    (by
      simpa using DisjointRead.atOffsets sp (dst := 0#64) (src := 2016)
        (width := 1920) (count := 24) (by decide)) backup
  obtain ⟨_, v, setup, call, frame, witnessEq, bit, link, item, empty, passed⟩ :=
    secondWithHeaders (f := fl) (fs := fs) (Eval.preserve go text ctx.exec)
      ctx.safe ctx.read ctx.write cur args ((above stores _ _ (by decide) (by decide)).trans main)
      front back ctx.target ctx.exec
  have writes : Framed t.mem v.mem sp 2568 := fun a k safe =>
    (frame a k safe).trans (stores a k (fun i hi => le_trans (by decide : 1920 ≤ 2568)
      (safe i hi)))
  refine ⟨valid, v, go.trans setup, call,
    ⟨call.2.1, call.2.2.2.2.1, saved.after writes, passed,
      witnessEq.trans ((above stores _ _ (by decide) (by decide)).trans selected), link, ?_⟩,
    bit ▸ clear, empty, item, writes⟩
  exact fun a k safe => (writes _ _ (stackPrefix safe.2.2.1 (by decide))).trans (keeps a k safe)

/-- From the successful unlocking RET, VerifyScript passes the
same nonempty stack to the locking call without taking the P2SH
allocation path. -/
theorem UnlockPushed.pass
    (h : UnlockPushed p live response bias move sp low fs (r 9) buf fresh ptr bytes s t)
    (ctx : Context p m bias sp fs (r 9) canary) (off : r 1 = 0)
    (resources : Zero p live remaining m bias sp low fs canary r)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (start : UnlockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s) :
    CheckedArrives p t (SplitCall p live (bias + coreAMD64VerifyScriptBase) sp low fs
      canary r m fresh ptr bytes) := by
  obtain ⟨unlocked, top, bp, header, backup⟩ :=
    h.restored start ctx.status resources.copy.depth resources.frame
  have liveText : Span live (bias + coreAMD64VerifyScriptBase) part.size := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (resources.text.2.2.mono resources.subset).field 0 part.size (by decide +kernel)
  have text := h.mapped resources.copy.write
    (Eval.preserve path ctx.text ctx.exec) ctx.exec liveText
  obtain ⟨valid, v, path, call, state, bit, empty, item, writes⟩ :=
    unlocked.passHeaders ctx off h.2.2.2.1 h.2.2.2.2.2.2.1 top bp header backup text
  obtain ⟨_, _, saved, inputs, selected, main, keeps⟩ := state
  exact ⟨valid, v, path, call, saved, inputs, selected, bit, main, empty, item,
    h.2.1, h.2.2.1, h.holds resources.frame writes, keeps⟩

end BtcLean.Impl.ISA.X86.Verify
