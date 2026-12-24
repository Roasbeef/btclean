import BtcLean.Impl.ISA.RV64.VerifyStackSources
import BtcLean.Impl.ISA.RV64.VerifyStackSaved

/-!
  # The complete stack copy between the two interpreter calls

  With P2SH on, VerifyScript copies the stack before it runs the locking
  script. This module runs the array allocation, the copy loop and the
  installation of the new vector for every stack that a push sequence of at
  most 1,000 tokens can leave.

  Checked claims:
  * Both stacks are owned at the join, with the original bytes.
  * The copy changes nothing in the caller's protected memory.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp low allocate)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live kept frames)
open Flagged (backup BackupCode Unlocked registers)
open StackItems
open BtcLean.Script (Flags)
open Verify

set_option maxRecDepth 65536

variable {r : Nat → Word} {s t : State} {m heap : Memory} {sig pk : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array a : Word} {capacity n : Nat} {items : Items}

/-- The path of the copy: one array request, one iteration for each item
and the installation of the new vector. -/
def ViaCopy (items : Items) (s t : State) : Prop :=
  ∃ u v, Eval.Numeric.ViaNew permissions (fun _ => True) stackReply coreRV64OperatorNewBase
      (coreRV64VerifyScriptBase + 748) sp (word (24 * items.length)) backup s u ∧
    ViaItems 0 items u v ∧ CheckedTrace permissions v t

/-- The array request enters the loop with both cursors, the byte count and
the P2SH bit in place. -/
theorem startCopy (code : BackupCode s.mem) (pc : s.pc = coreRV64VerifyScriptBase + 224)
    (held : Live r sp 0x6028 s.regs) (onFlag : r 13 &&& 1 = 1) (main : s.regs 26 = sp + 56)
    (yes : s.regs 10 = 1) (pos : 0 < n) (limit : n ≤ 1000)
    (first : readLE s.mem (sp + 56) 8 = array)
    (last : readLE s.mem (sp + 64) 8 = array + word (24 * n)) :
    ∃ t, Eval.Numeric.ViaNew permissions (fun _ => True) stackReply coreRV64OperatorNewBase
        (coreRV64VerifyScriptBase + 748) sp (word (24 * n)) backup s t ∧
      t.pc = coreRV64VerifyScriptBase + 834 ∧ Live r sp 0x6028 t.regs ∧
      t.regs 26 = sp + 56 ∧ t.regs 18 = s.regs 18 ∧ t.regs 21 = backup ∧
      t.regs 22 = array ∧ t.regs 27 = array + word (24 * n) ∧
      readLE t.mem sp 8 = word (24 * n) ∧ readLE t.mem (sp + 8) 8 = 1 ∧
      readLE t.mem (sp + 16) 8 = backup ∧ Framed s.mem t.mem sp 24 := by
  have safe : DisjointRead sp 24 coreRV64VerifyScriptBase verdictCode.size :=
    EngineWitness.separate (by decide) (by decide +kernel) (.inl (by decide))
  obtain ⟨call, path, target, link, arg, active, keep, witness, front, back, bit, size, change⟩ :=
    requestStackCopy (depth := n) code.text (shorter safe (by decide)) frames.1 frames.2.1
      (by decide) held onFlag main yes pos limit first last code.ex
  rw [← pc] at path
  have site : call.pc = coreRV64OperatorNewBase := target
  have reply := arrayReply site active.1 link arg pos limit
  have abi := VerifyPairExample.allocated (fun _ => True) call backup
  have alloc : Eval.Numeric.ViaNew permissions (fun _ => True) stackReply coreRV64OperatorNewBase
      (coreRV64VerifyScriptBase + 748) sp (word (24 * n)) backup s (allocate call backup) :=
    ⟨call, _, path, site, site.symm ▸ path.mapped code.allocator code.entry.2,
      site.symm ▸ code.entry, active.1, link, arg, reply, abi, rfl, .refl⟩
  have stop : (allocate call backup).regs 27 = array + word (24 * n) :=
    (abi.2.1 27 (by decide)).trans back
  have src : (allocate call backup).regs 22 = array := (abi.2.1 22 (by decide)).trans front
  have more : (allocate call backup).regs 27 ≠ (allocate call backup).regs 22 := by
    rw [stop, src]
    intro eq
    have eq := congrArg BitVec.toNat (add_left_cancel (eq.trans (BitVec.add_zero array).symm))
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
    change 24 * n = 0 at eq
    omega
  obtain ⟨t, tail, next, written, live', slot, retained⟩ :=
    saveCopyVector (path.mapped code.text code.ex.2) safe frames.2.1 (by decide)
      (active.resumed abi) more code.ex
  have route : CheckedTrace permissions (allocate call backup) t := by
    unfold allocate
    rw [link]
    exact tail
  have frame : Framed s.mem t.mem sp 24 := by
    rw [written]
    exact Framed.write (by decide) fun a k outside => change _ _ (shorter outside (by decide))
  refine ⟨t, Eval.Numeric.ViaNew.append alloc route, next, live',
    (retained 26 (by decide)).trans ((abi.2.1 26 (by decide)).trans keep),
    (retained 18 (by decide)).trans ((abi.2.1 18 (by decide)).trans witness),
    slot, (retained 22 (by decide)).trans src, (retained 27 (by decide)).trans stop,
    ?_, ?_, ?_, frame⟩
  · rw [written]
    exact ((EngineWitness.separate (by decide) (by decide) (by decide) :
      DisjointRead (sp + 16) 8 sp 8).read_store _ _).trans size
  · rw [written]
    exact ((DisjointRead.atOffsets _ (by decide) :
      DisjointRead (sp + 16) 8 (sp + 8) 8).read_store _ _).trans bit
  · rw [written, readLE_store64]
    rfl

/-- The saved region is separate from the verifier's frame. -/
theorem regionApart : DisjointRead backup regionSize sp 720 :=
  EngineWitness.separate (by decide) (by decide) (.inr (by decide))

/-- Protected data is outside the spills, the saved region and the header. -/
theorem copy_protected {b c : Memory} (spill : Framed m b sp 24)
    (copy : Framed b c backup regionSize) (install : Framed c heap (sp + 80) 24)
    (safe : Protected live sp low (r 15) a n) : readLE heap a n = readLE m a n := by
  have far : DisjointRead backup regionSize a n := by
    intro i hi
    have before : (a + BitVec.ofNat 64 i).toNat < 0x4000000 := safe.1.2 i hi
    by_contra! hit
    have lo := (SequencePool.region (by decide : backup.toNat + regionSize ≤ 2 ^ 64) hit).1
    exact (not_lt_of_ge lo) (before.trans_le (by decide))
  exact (install _ _ (safe.2.2.1.storeField 80 24 (by decide))).trans
    ((copy _ _ far).trans (spill _ _ (shorter safe.2.2.1 (by decide))))

/-- The verifier's saved registers, return address and canary survive. -/
theorem copy_saved {b c : Memory} (spill : Framed m b sp 24)
    (copy : Framed b c backup regionSize) (install : Framed c heap (sp + 80) 24)
    (h : Saved m sp 0xc0ffee r) : Saved heap sp 0xc0ffee r := by
  apply h.after
  intro off lo hi
  have suffix : DisjointRead (sp + 80) 24 (sp + off) 8 := by
    apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := i.isLt
    change 24 ≤ (2 ^ 64 - 80 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  exact (install _ _ suffix).trans
    ((Verify.keeps_outside copy regionApart (lo := 600) off lo hi).trans
      (Verify.keeps_upper spill off (by omega) hi))

/-- Bytes below the saved region are separate from it. -/
theorem region_after (lower : ∀ i < n, (a + BitVec.ofNat 64 i).toNat < backup.toNat) :
    DisjointRead backup regionSize a n := by
  intro i hi
  by_contra! hit
  have lo := (SequencePool.region (by decide : backup.toNat + regionSize ≤ 2 ^ 64) hit).1
  exact (not_lt_of_ge lo) (lower i hi)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the join before the locking script, the verifier owns the original
stack and the copy. -/
structure Copied (flags : Flags) (sig pk : List UInt8) (array : Word) (capacity : Nat)
    (items : Items) (t : State) : Prop where
  /-- The copy has been installed. -/
  pc : t.pc = coreRV64VerifyScriptBase + 254
  /-- The verifier's own registers are live. -/
  args : Live (registers flags) sp 0x6028 t.regs
  /-- The selected witness still points into the caller's memory. -/
  witness : t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12)
  /-- The main stack is the locking script's argument. -/
  main : t.regs 26 = sp + 56
  /-- The P2SH selector is still set. -/
  bit : readLE t.mem (sp + 8) 8 = 1
  /-- The verifier still owns the original stack. -/
  stack : MainStack permissions live t.mem sp array capacity items
  /-- The verifier separately owns the copy. -/
  copy : SavedStack t.mem items
  /-- The verifier's saved registers and guard are intact. -/
  saved : Saved t.mem sp 0xc0ffee (registers flags)
  /-- Every protected caller input is preserved. -/
  keep : ∀ a k, Protected live sp low (registers flags 15) a k →
    readLE t.mem a k = readLE (memory sig pk) a k

/-- The successful return of any legal push sequence runs the copy and
reaches the join with two independently owned stacks. -/
theorem copied (h : Unlocked flags sig pk tokens array capacity items s)
    (seq : Spend.PushSequence sig tokens) (limit : tokens.length ≤ 1000)
    (small : pk.length ≤ 10000) (onFlag : registers flags 13 &&& 1 = 1) :
    ∃ t, ViaCopy items s t ∧ Copied flags sig pk array capacity items t := by
  obtain ⟨len, early, slot, most, inputs⟩ := sources h seq limit
  obtain ⟨pc, yes, main, witness, args, _, saved, keep⟩ := h.frame
  have code := h.backupCode small
  have stack := h.stack
  have pos : 0 < items.length := List.length_pos_of_ne_nil stack.nonempty
  have few : items.length ≤ 1000 := by omega
  have header := stack.header
  obtain ⟨u, alloc, next, active, both, key, dst, src, last, count, bit, pointer, spill⟩ :=
    startCopy code pc args onFlag main yes pos few header.1 header.2.1
  have frame : Span live sp 720 := kept (by decide)
  have base := SequencePool.headers_nat most
  have slots : DisjointRead sp 720 array (24 * capacity) := stack.apart frame
  have fits := stack.fits
  have arrayLow : DisjointRead backup regionSize array (24 * capacity) := by
    rw [slot]
    exact EngineWitness.separate (by decide) (by omega) (.inr (by
      change _ ≤ 0x4300000
      omega))
  have sized : Sized items := by
    intro item member
    have there : item.2 ∈ tokens.map Script.Token.data := h.order ▸ List.mem_map_of_mem member
    obtain ⟨token, held, eq⟩ := List.mem_map.mp there
    rw [← eq]
    exact seq.bounds token held
  have inputs' : Sources u.mem array items := by
    intro j hj
    have item := inputs j hj
    have member : (items[j].1, items[j].2) ∈ items := List.getElem_mem hj
    have full := List.ne_nil_of_length_pos (sized _ member).1
    unfold SourceItem at item ⊢
    rw [ite_eq_right full] at item ⊢
    exact item.after spill (shorter (slots.field (24 * j) 24 (by omega)) (by decide))
      (shorter ((stack.owned.fresh member).apart frame).flip (by decide))
  obtain ⟨v, loop, atExit, held, witness', main', saves, within⟩ :=
    copyItems items (i := 0) (Flagged.BackupCode.spilled code spill) next active stack.nonempty
      (by omega) (dst.trans (BitVec.add_zero _).symm) src last inputs'
  have change := within.framed (by omega)
  have image := code_stored (Flagged.BackupCode.spilled code spill) change
  have length : readLE v.mem sp 8 = word (24 * items.length) :=
    (change _ _ (by simpa using regionApart.field 0 8 (by decide))).trans count
  have where' : readLE v.mem (sp + 16) 8 = backup :=
    (change _ _ (regionApart.field 16 8 (by decide))).trans pointer
  have safe : DisjointRead sp 104 coreRV64VerifyScriptBase verdictCode.size :=
    EngineWitness.separate (by decide) (by decide +kernel) (.inl (by decide))
  obtain ⟨t, path, atJoin, regs, chosen, original, installed, write⟩ :=
    installCopyBytes image.text safe frames.1 frames.2.1 (by decide) held length where' image.ex
  rw [← atExit] at path
  have flag : readLE t.mem (sp + 8) 8 = 1 :=
    (write _ _ (DisjointRead.atOffsets _ (by decide))).trans
      ((change _ _ (regionApart.field 8 8 (by decide))).trans bit)
  have reads : ∀ a k, DisjointRead sp 720 a k → DisjointRead backup regionSize a k →
      readLE t.mem a k = readLE s.mem a k := fun a k gap far =>
    (write _ _ (gap.storeField 80 24 (by decide))).trans
      ((change _ _ far).trans (spill _ _ (shorter gap (by decide))))
  have stack' : MainStack permissions live t.mem sp array capacity items := by
    refine { stack with header := header.after ?_, entries := ?_ }
    · have gap : DisjointRead (sp + 80) 24 (sp + 56) 24 := DisjointRead.atOffsets _ (by decide)
      have low' : DisjointRead sp 24 (sp + 56) 24 :=
        EngineWitness.separate (by decide) (by decide) (.inl (by decide))
      intro i hi
      exact (write _ _ (gap.field i 8 hi)).trans
        ((change _ _ ((regionApart.field 56 24 (by decide)).field i 8 hi)).trans
          (spill _ _ (low'.field i 8 hi)))
    refine stack.entries.after (headersOfReads fun i k fit => ?_)
      (stack.owned.protectedReads fun a k span gap => ?_)
    · exact reads _ _ (slots.field i k (by omega)) (arrayLow.field i k (by omega))
    refine reads _ _ (gap _ _ frame) (region_after fun i hi => ?_)
    have := early _ (span.2 i hi)
    change _ < 0x4300000
    omega
  have final : Saves t.mem 0 items := by
    intro j hj
    have pos := (sized _ (List.getElem_mem hj)).1
    have bound := (sized _ (List.getElem_mem hj)).2
    have held := saves j hj
    obtain ⟨cellGap, areaGap⟩ :=
      cellBefore (i := 0 + j) (n := items[j].2.length) (a := sp + 80) (k := 24) (by omega) bound
        (by decide)
    rw [place, ite_eq_right (List.ne_nil_of_length_pos pos)] at held ⊢
    exact ⟨held.1.after fun i hi => write _ _ (cellGap.flip.field i 8 hi),
      fun i hi => (write.byte areaGap.flip hi).trans (held.2 i hi)⟩
  exact ⟨t, ⟨u, v, alloc, loop, path⟩, atJoin, regs,
    chosen.trans (witness'.trans (key.trans witness)),
    original.trans (main'.trans both), flag, stack', savedStack sized few installed final,
    copy_saved spill change write saved,
    fun a k ok => (copy_protected (r := registers flags) spill change write ok).trans (keep a k ok)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
