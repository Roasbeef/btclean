import BtcLean.Impl.ISA.RV64.ExecuteCheckSigClear
import BtcLean.Impl.ISA.RV64.ExecuteRipemdLoop

/-!
  # Counting the two identical clear loops on RV64

  Checked claims:
  * Four checked iterations cover the 256-byte loop range.
  * The continuation preserves the signature and engine registers.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}

variable {i : Nat} {site : Word}

/-- A clear loop has visited the first i groups of eight words. -/
def ClearPoint (m : Memory) (r : Nat → Word) (site dst : Word) (i : Nat) (s : State) : Prop :=
  s.pc = (if i < 4 then site else site + 40) ∧ SignatureRegs r s.regs ∧
  s.regs 6 = dst + word 256 ∧ s.regs 5 = dst + word (64 * i) ∧
  Framed m s.mem dst 256

/-- A group test reaches the next loop point with the three words
of the second slice preserved from this iteration. -/
theorem ClearPoint.advanceAll (point : ClearPoint m r site sp i s) (below : i < 4)
    (mapped : Mapped site clearCode m)
    (ex : TextAccess p site clearCode.size)
    (safe : DisjointRead sp 256 site clearCode.size)
    (write : Span p.writable sp 256) (aligned : sp.toNat % 8 = 0) :
    CheckedArrives p s (fun t =>
      ClearPoint m r site sp (i + 1) t ∧ SecondSliceRegs s.regs t.regs) := by
  obtain ⟨pc, regs, stop, ptr, frame⟩ := point
  rw [ite_eq_left below] at pc
  have fit : 64 * i + 64 ≤ 256 := by omega
  have addr : (sp + word (64 * i)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨t, trace, branch, saved, endAt, next, fields, tail⟩ :=
    clearGroupAll (r := s.regs) (frame.mapped safe mapped) ex
      (safe.storeField (64 * i) 64 fit) (write.field (64 * i) 64 fit) addr ptr
  rw [show site + 0 = site from BitVec.add_zero site, ← pc] at trace
  refine ⟨t, trace, ?_, tail⟩
  refine ⟨?_, regs.trans saved, endAt.trans stop, ?_, fun a k gap =>
    (fields a k (gap.storeField (64 * i) 64 fit)).trans (frame a k gap)⟩
  · have inc : word (64 * i) + 64 = word (64 * (i + 1)) := by
      rw [Nat.mul_succ, word, word, BitVec.ofNat_add]
      rfl
    simp only [branch, stop, BitVec.add_assoc, inc,
      Core.Copy.ptr_eq sp (n := 256) (i := 64 * (i + 1)) (by decide) (by omega)]
    split <;> rename_i h
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega)]
  · rw [next, Nat.mul_succ, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

/-- The checked block advances one group and tests the actual end pointer. -/
theorem ClearPoint.advance (point : ClearPoint m r site sp i s) (below : i < 4)
    (mapped : Mapped site clearCode m)
    (ex : TextAccess p site clearCode.size)
    (safe : DisjointRead sp 256 site clearCode.size)
    (write : Span p.writable sp 256) (aligned : sp.toNat % 8 = 0) :
    CheckedArrives p s (ClearPoint m r site sp (i + 1)) := by
  obtain ⟨t, path, next, _⟩ := point.advanceAll below mapped ex safe write aligned
  exact ⟨t, path, next⟩

/-- Four iterations preserve both slice arguments and limit the
writes to the first 256 bytes. -/
theorem clearLoopAll (mapped : Mapped site clearCode s.mem)
    (ex : TextAccess p site clearCode.size)
    (safe : DisjointRead sp 256 site clearCode.size)
    (write : Span p.writable sp 256) (aligned : sp.toNat % 8 = 0)
    (pc : s.pc = site) (stop : s.regs 6 = sp + word 256) (ptr : s.regs 5 = sp) :
    CheckedArrives p s (fun t => t.pc = site + 40 ∧ SignatureRegs s.regs t.regs ∧
      t.regs 5 = sp + word 256 ∧ Framed s.mem t.mem sp 256 ∧ SecondSliceRegs s.regs t.regs) := by
  have init : ClearPoint s.mem s.regs site sp 0 s := by
    refine ⟨pc, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, stop, ?_, fun _ _ _ => rfl⟩
    simp [ptr, word]
  let P (j : Nat) (u : State) :=
    ClearPoint s.mem s.regs site sp j u ∧ SecondSliceRegs s.regs u.regs
  have start : P 0 s := ⟨init, rfl, rfl, rfl⟩
  obtain ⟨t, trace, ⟨after, saved, _, next, frame⟩, extra⟩ :=
    Core.Copy.run (n := 4) (rel := CheckedStep p) P s start (by
      intro j hi u state
      obtain ⟨v, path, point, tail⟩ := state.1.advanceAll hi mapped ex safe write aligned
      exact ⟨v, path, point, state.2.trans tail⟩)
  exact ⟨t, trace, after, saved, next, frame, extra⟩

/-- The checked back edge runs exactly four groups at the chosen
site. Writes stay in the first 256 bytes of the reserved object. -/
theorem clearLoop (mapped : Mapped site clearCode s.mem)
    (ex : TextAccess p site clearCode.size)
    (safe : DisjointRead sp 256 site clearCode.size)
    (write : Span p.writable sp 256) (aligned : sp.toNat % 8 = 0)
    (pc : s.pc = site) (stop : s.regs 6 = sp + word 256) (ptr : s.regs 5 = sp) :
    CheckedArrives p s (fun t => t.pc = site + 40 ∧ SignatureRegs s.regs t.regs ∧
      t.regs 5 = sp + word 256 ∧ Framed s.mem t.mem sp 256) := by
  obtain ⟨t, trace, pc, saved, next, frame, _⟩ :=
    clearLoopAll mapped ex safe write aligned pc stop ptr
  exact ⟨t, trace, pc, saved, next, frame⟩

/-- The 56-byte loop and tail are executable at either site in the
linked opcode. Both sites are disjoint from the destination. -/
theorem clearSite (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (chosen : site = btcdRV64OpcodeCheckSigBase + 330 ∨
      site = btcdRV64OpcodeCheckSigBase + 1656)
    (safe : DisjointRead sp 288 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :
    Mapped site clearCode m ∧ TextAccess p site clearCode.size ∧
    DisjointRead sp 288 site clearCode.size := by
  rcases chosen with rfl | rfl
  · rw [clearCode_first]
    exact ⟨region_mapped mapped 330 56, ⟨by decide, region_span ex.2 (off := 330)
      (len := 56) (by decide)⟩, region_apart safe (off := 330) (len := 56) (by decide)⟩
  · rw [clearCode_second]
    exact ⟨region_mapped mapped 1656 56, ⟨by decide, region_span ex.2 (off := 1656)
      (len := 56) (by decide)⟩, region_apart safe (off := 1656) (len := 56) (by decide)⟩

/-- At any measured copy of the zeroing loop and tail, the four
iterations and four final stores preserve both arguments and the engine. -/
theorem clearRegion (code : Mapped site clearCode s.mem)
    (access : TextAccess p site clearCode.size)
    (apart : DisjointRead sp 288 site clearCode.size)
    (write : Span p.writable sp 288) (aligned : sp.toNat % 8 = 0)
    (pc : s.pc = site) (stop : s.regs 6 = sp + word 256) (ptr : s.regs 5 = sp) :
    CheckedArrives p s (fun t => t.pc = site + 56 ∧ SignatureRegs s.regs t.regs ∧
      SecondSliceRegs s.regs t.regs ∧ Framed s.mem t.mem sp 288) := by
  have head : DisjointRead sp 256 site clearCode.size := by
    simpa using apart.storeField 0 256 (by decide)
  obtain ⟨u, path, next, regs, here, keep, tail⟩ := clearLoopAll code access head
    (by simpa using write.field 0 256 (by decide)) aligned pc stop ptr
  have align : (sp + word 256).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨v, trace, after, saved, frame⟩ := clearEnd (r := u.regs)
    (keep.mapped head code) access (apart.storeField 256 32 (by decide))
    (write.field 256 32 (by decide)) align here
  rw [← next] at trace
  refine ⟨v, path.trans trace, after, saved.symm ▸ regs, saved.symm ▸ tail, ?_⟩
  intro a k gap
  exact (frame _ _ (gap.storeField 256 32 (by decide))).trans
    (keep _ _ (by simpa using gap.storeField 0 256 (by decide)))

/-- The checked loop and its final four stores retain all reads
outside the 288-byte object and reach the next instruction. -/
theorem clearObject (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig s.mem)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (chosen : site = btcdRV64OpcodeCheckSigBase + 330 ∨
      site = btcdRV64OpcodeCheckSigBase + 1656)
    (safe : DisjointRead sp 288 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (write : Span p.writable sp 288) (aligned : sp.toNat % 8 = 0)
    (pc : s.pc = site) (stop : s.regs 6 = sp + word 256) (ptr : s.regs 5 = sp) :
    CheckedArrives p s (fun t => t.pc = site + 56 ∧ SignatureRegs s.regs t.regs ∧
      Framed s.mem t.mem sp 288) := by
  obtain ⟨code, access, apart⟩ := clearSite mapped ex chosen safe
  obtain ⟨t, trace, next, regs, _, keep⟩ :=
    clearRegion code access apart write aligned pc stop ptr
  exact ⟨t, trace, next, regs, keep⟩

end BtcLean.Impl.ISA.RV64.Execute
