import BtcLean.Impl.ISA.X86.VerifyStackKept
import BtcLean.Impl.ISA.X86.VerifyPushTemplates
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodTemplateInputs

/-!
  # The x86-64 verifier after its second interpreter call

  The interpreter left the verifier's frame and the caller's memory alone.
  This module collects what VerifyScript needs for the rest of its run.

  Checked claims:
  * The epilogue finds the caller's registers, return address and guard.
  * A locking script that starts with a nonempty push matches no template.
  * The saved flags, witness and copy have the values of the original call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open KeyHash (flagMemory flagRegisters)
open StackItems (Items)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (Sized savedFrom_length savedFrom_get)

variable {flags : Script.Flags} {sig tail rest : List UInt8} {token : Script.Token} {op : UInt8}
  {items : Items} {m : Memory} {empty : Bool} {s out : State} {a : Word}
  {capacity k cap : Nat} {pk : List UInt8}

/-- The verifier's state after the second interpreter call. -/
structure Home (flags : Script.Flags) (items : Items) (empty : Bool) (out : State) : Prop where
  /-- Control is at the instruction after the call. -/
  pc : out.pc = coreAMD64VerifyScriptBase + 523
  /-- The thread base is unchanged. -/
  tls : out.fsBase = 0x6000
  /-- The interpreter popped its return address. -/
  top : out.regs 4 = sp + 1856
  /-- RBP and the status pointer are restored. -/
  regs : out.regs 5 = sp + 2624 ∧ out.regs 15 = registers 9
  /-- The epilogue's inputs are in place. -/
  env : Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee 0x5000
    (flagRegisters flags) out.mem
  /-- Both template helpers return false. -/
  tests : TemplateReady permissions out.mem coreAMD64VerifyScriptBase sp 0x6000 (registers 6)
  /-- The template branches read these inputs. -/
  inputs : ∀ array last, readLE out.mem (sp + 1984#64) 8 = array →
    readLE out.mem (sp + 1992#64) 8 = last →
    TemplateInputs permissions out.mem sp (registers 6) Core.SequenceWitness.address array last
      flags.p2sh flags.witness empty
  /-- The copy of the first stack is intact. -/
  copy : if flags.p2sh then SavedStack out.mem items
    else Output.Header out.mem (sp + 2016#64) 0 0 0

/-- Images and script fields for the template helpers. -/
private theorem scriptFields {heap : Memory} (h : Quiet s.mem out.mem)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (small : pk.length ≤ 10000)
    (frame : ∀ a k, DisjointRead sp 2632 a k → readLE heap a k = readLE out.mem a k) :
    Core.Storage heap (registers 6) data pk.length ∧
      Core.ScriptRange heap data (data + word pk.length) pk := by
  have obj : s.regs 6 = registers 6 := lock.call.2.2.2.2.2.2.1
  have layout := lock.program.storage
  have view := lock.program.view
  rw [obj] at layout
  have object : (registers 6).toNat + 32 ≤ 0x4000 := by decide
  have place : data.toNat = 0x10000 := rfl
  have read {a : Word} {k : Nat} (fit : a.toNat + k ≤ 0x4000 ∨
      0x10000 ≤ a.toNat ∧ a.toNat + k ≤ 0x174e0) : readLE heap a k = readLE s.mem a k := by
    have above {b : Word} {n : Nat} (lo : 0x174e0 ≤ b.toNat) (hi : b.toNat + n ≤ 0x2a000) :
        DisjointRead b n a k := separate (by omega) (by omega) (by omega)
    have status : DisjointRead (registers 9) 4 a k :=
      separate (by decide) (by omega) (by
        rw [show (registers 9).toNat = 0x4000 from rfl]
        omega)
    rw [frame a k (above (by decide) (by decide)), h a k (.inl (by omega))
      (above (by decide) (by decide)) (above (by decide) (by decide))
      (above (by decide) (by decide)) status]
  constructor
  · unfold Core.Storage
    rw [read (a := registers 6 + 28) (k := 4) (.inl (by decide)),
      read (a := registers 6) (k := 8) (.inl (by decide))]
    exact layout
  apply view.after
  intro i hi
  have loc : (data + word i).toNat = 0x10000 + i := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have eq := read (a := data + word i) (k := 1) (.inr (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Both template helpers return false for a script that starts with a push. -/
theorem Quiet.templates (h : Quiet s.mem out.mem)
    (lock : Lock flags (op :: tail) capacity items (flagMemory m empty sig (op :: tail)) s)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length) :
    TemplateReady permissions out.mem coreAMD64VerifyScriptBase sp 0x6000 (registers 6) := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have verdict : TemplateText permissions out.mem sp coreAMD64VerifyScriptBase verdictCode := by
    have full := h.image lock (Core.Legacy.Loader.mapped (i := imageIndex coreAMD64VerifyScriptBase)
      (ordered small) rfl (Core.SplitScript.apart (by decide +kernel))) (by decide +kernel)
    have text := region_mapped full 0 2080
    rw [BitVec.add_zero, ← verdictCode_eq] at text
    exact ⟨text, executable (by decide) (by decide +kernel),
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
  have p2sh : TemplateText permissions out.mem sp (coreAMD64VerifyScriptBase + 0x265a0)
      coreAMD64IsPayToScriptHash :=
    ⟨h.image lock (Core.Legacy.Loader.mapped (i := imageIndex coreAMD64IsPayToScriptHashBase)
      (ordered small) rfl (Core.SplitScript.apart (by decide +kernel))) (by decide +kernel),
      executable (by decide) (by decide +kernel),
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
  have program : TemplateText permissions out.mem sp (coreAMD64VerifyScriptBase + 0x26c60)
      coreAMD64IsWitnessProgram :=
    ⟨h.image lock (Core.Legacy.Loader.mapped (i := imageIndex coreAMD64IsWitnessProgramBase)
      (ordered small) rfl (Core.SplitScript.apart (by decide +kernel))) (by decide +kernel),
      executable (by decide) (by decide +kernel),
      separate (by decide) (by decide +kernel) (by decide +kernel)⟩
  have rd : UserSpan permissions.readable sp 2632 := readable (by decide)
  have wr : UserSpan permissions.writable sp 2632 := writable (by decide) (by decide)
  have place : data.toNat = 0x10000 := rfl
  have obj : DisjointRead sp 2632 (registers 6) 32 := separate (by decide) (by decide) (by decide)
  have bytes : DisjointRead sp 2632 data (op :: tail).length :=
    separate (by decide) (by omega) (.inr (by rw [place, show sp.toNat = 0x275c0 from rfl]; omega))
  have span : UserSpan permissions.readable data (op :: tail).length := readable (by omega)
  refine ⟨verdict, rd, wr, by decide, ?_, ?_⟩
  · intro heap rs f err frame args ptr miss
    apply callP2SHWith (verdict.after frame) rd wr p2sh.2.1 _ args ptr miss
    intro mem regs fl next top link script
    have image := (p2sh.after frame).after next
    obtain ⟨layout, view⟩ := scriptFields (heap := mem) h lock small
      (fun a k safe => (next a k safe).trans (frame a k safe))
    have gap := obj.storeField 1840 24 (by decide)
    refine p2shMissWith image.1 (image.2.2.storeField 1840 24 (by decide))
      (Spend.xSlot rd (by decide)) (Spend.xSlot wr (by decide)) top link
      (by rw [script]; exact readable (by decide))
      (by rw [script]; exact gap.field 28 4 (by decide)) (by rw [script]; exact layout) small ?_
      (readable (by decide)) (separate (by decide) (by decide) (by decide)) image.2.1
    intro _ _
    rw [script]
    exact pushHead view (readable (by decide)) gap span (bytes.storeField 1840 24 (by decide))
      parse pos
  intro heap rs f err frame args ptr slot
  apply callWitnessWith (verdict.after frame) rd wr program.2.1 _ args ptr slot
  intro mem regs fl next top link script
  have image := (program.after frame).after next
  obtain ⟨layout, view⟩ := scriptFields (heap := mem) h lock small
    (fun a k safe => (next a k safe).trans (frame a k safe))
  have gap := obj.storeField 1792 72 (by decide)
  refine witnessMissWith image.1 (image.2.2.storeField 1792 72 (by decide))
    (Spend.xSlot rd (by decide)) (Spend.xSlot wr (by decide)) top link
    (by rw [script]; exact readable (by decide))
    (by rw [script]; exact gap.field 28 4 (by decide)) (by rw [script]; exact layout) small ?_
    (readable (by decide)) (separate (by decide) (by decide) (by decide)) image.2.1
  intro _ _
  rw [script]
  exact pushHead view (readable (by decide)) gap span (bytes.storeField 1792 72 (by decide))
    parse pos

/-- The verifier's epilogue has its original inputs. -/
theorem Quiet.cleanup (h : Quiet s.mem out.mem)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (small : pk.length ≤ 10000) :
    Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee 0x5000
      (flagRegisters flags) out.mem := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have full := h.image lock (Core.Legacy.Loader.mapped (i := imageIndex coreAMD64VerifyScriptBase)
    (ordered small) rfl (Core.SplitScript.apart (by decide +kernel))) (by decide +kernel)
  have text := region_mapped full 0 873
  rw [BitVec.add_zero, ← part_eq] at text
  have delete := h.image lock (Core.Legacy.Loader.mapped (i := imageIndex coreAMD64SizedDeleteBase)
    (ordered small) rfl (Core.SplitScript.apart (by decide +kernel))) (by decide +kernel)
  have init := SequencePool.caller small
  have page (a : Word) (k : Nat) (safe : a.toNat + k ≤ 2 ^ 64 ∧ 0x3000 ≤ a.toNat) :
      readLE (flagMemory m empty sig pk) a k = readLE (memory pk) a k :=
    Core.SplitScript.frame (memory pk) sig a k (Core.SplitScript.apart ⟨safe.1, .inr safe.2⟩)
  have link : readLE out.mem (sp + 2632#64) 8 = 0x5000 :=
    ((h.source lock (by decide) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans (page _ _ (by decide))).trans init.2
  have guard : readLE out.mem (0x6000 + 40) 8 = 0xc0ffee :=
    ((h.source lock (by decide) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans (page _ _ (by decide))).trans init.1
  have old := lock.args.2.2.1
  have apart (a : Word) (k : Nat) (one : DisjointRead sp 2632 a k)
      (two : DisjointRead (registers 9) 4 a k) : Outside sp (flagRegisters flags 9) a k :=
    ⟨one, fun _ => two⟩
  refine ⟨⟨text, executable (by decide) (by decide +kernel), held (by decide +kernel)⟩,
    ⟨delete, executable (by decide) (by decide +kernel), held (by decide +kernel)⟩,
    readable (by decide), writable (by decide) (by decide), held (by decide), by decide, rfl,
    ⟨readable (by decide), apart _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), link, by decide⟩, ?_,
    readable (by decide), apart _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), held (by decide), guard⟩
  simp (disch := decide) only [Saved, h.slot]
  exact old

/-- The interpreter's return and the untouched memory give this state. -/
theorem Quiet.home (h : Quiet s.mem out.mem)
    (lock : Lock flags (op :: tail) capacity items (flagMemory m empty sig (op :: tail)) s)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length)
    (sized : Sized items) (limit : items.length ≤ 1000)
    (pc : out.pc = coreAMD64VerifyScriptBase + 523) (tls : out.fsBase = 0x6000)
    (restored : GetOp.Restored s.regs out.regs) : Home flags items empty out := by
  obtain ⟨_, _, top, bp, status, _⟩ := lock.call
  obtain ⟨rsp, _, rbp, _, _, _, err⟩ := restored
  rw [top, BitVec.add_assoc] at rsp
  obtain ⟨_, _, _, args, selected, _⟩ := lock.args
  have word32 : (readLE out.mem (sp + 1960#64) 4).truncate 32 = Spend.coreFlagWord flags := by
    rw [h.slot 1960#64 4 (by decide) (by decide) (by decide) (by decide), args.2.2.2.1]
    simp [flagRegisters, BitVec.zeroExtend, BitVec.truncate]
  refine ⟨pc, tls, rsp, ⟨rbp.trans bp, err.trans status⟩, h.cleanup lock small,
    h.templates lock small parse pos, fun array last start stop => ?_, ?_⟩
  · refine ⟨(h.slot 1928#64 8 (by decide) (by decide) (by decide) (by decide)).trans args.2.1,
      ?_, ?_, ?_, start, stop,
      (h.slot 1952#64 8 (by decide) (by decide) (by decide) (by decide)).trans selected, ?_,
      fun _ => separate (by decide) (by decide) (by decide)⟩
    · rw [h.slot 1896#64 4 (by decide) (by decide) (by decide) (by decide)]
      exact lock.bit
    · rw [word32]
      exact (Spend.coreFlagWord_masks flags).2.2.2.2.2.1
    · rw [word32, KeyHash.Backup.cleanClear]
    intro _
    refine ⟨readable (by decide), ?_⟩
    rw [h.source lock (by decide) (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide)),
      h.source lock (by decide) (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
    exact (flagMemory.cursors m empty sig small).2
  have head {x y z : Word} (old : Output.Header s.mem (sp + 2016#64) x y z) :
      Output.Header out.mem (sp + 2016#64) x y z := by
    simp only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] at old ⊢
    simp (disch := decide) only [h.slot]
    exact old
  have region (a : Word) (k : Nat) (lo : 0x4300000 ≤ a.toNat) (hi : a.toNat + k ≤ 0x4390000) :
      readLE out.mem a k = readLE s.mem a k := by
    have gap {b : Word} {n : Nat} (low : b.toNat + n ≤ 0x4300000) : DisjointRead b n a k :=
      separate (by omega) (by omega) (.inl (low.trans lo))
    exact h a k (.inr ⟨lo, hi⟩) (gap (by decide)) (gap (by decide)) (gap (by decide))
      (gap (by decide))
  have copy := lock.copy
  split at copy
  · rename_i enabled
    rw [ite_eq_left enabled]
    refine { copy with
      header := head copy.header
      entries := copy.entries.after (StackItems.headersOfReads fun i k fit => ?_) ?_ }
    · rw [savedFrom_length] at fit
      have loc : (backup + word i).toNat = 0x4300000 + i := by
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
        change (0x4300000 + i % 2 ^ 64) % 2 ^ 64 = _
        omega
      exact region _ _ (by omega) (by omega)
    intro a bytes member i hi
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem member
    rw [savedFrom_length] at hj
    rw [savedFrom_get items 0 j hj, Nat.zero_add] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have bound := (sized _ (List.getElem_mem hj)).2
    have base := area_toNat (i := j) (by omega)
    have loc : (area j + word i).toNat = 0x4300000 + 24000 + 528 * j + i := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    have same := region (area j + word i) 1 (by omega) (by omega)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
  rename_i off
  rw [ite_eq_right off]
  exact head copy

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
