import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBase
import BtcLean.Impl.ISA.RV64.ExecuteVerifierMaker
import BtcLean.Impl.ISA.RV64.ExecuteVerifierResume

/-!
  # The RV64 CHECKSIG opcode around either verifier constructor

  opcodeCheckSig has one block of code for legacy signatures and one for
  version-zero witness programs. Both clear an object, call their constructor
  and move the result twice. The witness block also tests the engine's cache of
  signature hashes before it joins the common error test.

  Checked claims:
  * The fields of the engine select the block.
  * Both blocks call their constructor with the same arguments.
  * Both blocks move the result to the same place and leave the error in the
    same registers.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {w : Bool} {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word} {s : State}

/-- The witness block clears its object with the same code. -/
private theorem clearCode_witness : clearCode = ISA.region btcdRV64OpcodeCheckSig 1200 56 :=
  (isa_region btcdRV64OpcodeCheckSig 1200 56).property

/-- The witness block moves the result with the same code. -/
private theorem moveCode_witness :
    moveCode = ISA.region btcdRV64OpcodeCheckSig 1282 108 ∧
    moveCode = ISA.region btcdRV64OpcodeCheckSig 1400 108 :=
  ⟨(isa_region btcdRV64OpcodeCheckSig 1282 108).property,
    (isa_region btcdRV64OpcodeCheckSig 1400 108).property⟩

/-- The first cleared object leads to the clear loop of the selected block. -/
theorem nextMaker (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (engine : r 16 = vm) (top : r 2 = sp) (access : Span p.readable vm 440)
    (align : vm.toNat % 8 = 0) (route : Route w vm m) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 386, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + (if w then 1200 else 1656) ∧
      SignatureRegs r t.regs ∧ t.regs 5 = sp + 736 ∧ t.regs 6 = sp + 992 ∧ t.mem = m) := by
  cases w with
  | false =>
    exact nextVerifier mapped ex engine top
      (Spend.rvSlot access align (by decide) (by decide) (by decide)) route
  | true =>
    simp only [↓reduceIte]
    rv_block mapped
    rw [engine]
    refine ⟨Spend.rvSlot access align (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by rw [beq_iff_eq]; exact route.1)]
    rv_block mapped
    rw [engine]
    refine ⟨Spend.rvSlot access align (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_left (by rw [beq_iff_eq]; exact route.2.1)]
    rv_block mapped 1200
    rw [top]
    exact ⟨_, .refl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The loop of the selected block clears the second object. -/
theorem clearMaker (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig s.mem)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead sp 288 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (write : Span p.writable sp 288) (aligned : sp.toNat % 8 = 0)
    (pc : s.pc = btcdRV64OpcodeCheckSigBase + (if w then 1200 else 1656))
    (stop : s.regs 6 = sp + word 256) (ptr : s.regs 5 = sp) :
    CheckedArrives p s (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + (if w then 1256 else 1712) ∧
      SignatureRegs s.regs t.regs ∧ Framed s.mem t.mem sp 288) := by
  cases w with
  | false =>
    obtain ⟨t, path, tpc, rest⟩ :=
      clearObject mapped ex (.inr rfl) safe write aligned pc stop ptr
    exact ⟨t, path, tpc.trans (by rw [BitVec.add_assoc]; rfl), rest⟩
  | true =>
    have code := region_mapped mapped 1200 56
    have access : TextAccess p (btcdRV64OpcodeCheckSigBase + 1200) clearCode.size := by
      rw [clearCode_witness]
      exact ⟨by decide, region_span ex.2 (off := 1200) (len := 56) (by decide)⟩
    have apart := region_apart safe (off := 1200) (len := 56) (by decide)
    rw [← clearCode_witness] at code apart
    obtain ⟨t, path, tpc, regs, _, framed⟩ :=
      clearRegion code access apart write aligned pc stop ptr
    exact ⟨t, path, tpc.trans (by rw [BitVec.add_assoc]; rfl), regs, framed⟩

/-- Both blocks pass the key, the signature and the engine to their
constructor. -/
theorem callMaker (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) (read : Span p.readable sp 1056) (aligned : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + (if w then 1256 else 1712), r, m⟩ (fun t =>
      t.pc = makerBase w ∧ t.regs 1 = makerBack w ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 16 = r 16 ∧
      t.regs 10 = readLE m (sp + 424) 8 ∧ t.regs 11 = readLE m (sp + 368) 8 ∧
      t.regs 12 = readLE m (sp + 400) 8 ∧
      t.regs 13 = r 10 ∧ t.regs 14 = r 11 ∧ t.regs 15 = r 12 ∧ t.mem = m) := by
  cases w with
  | false => exact callBaseVerifier mapped ex top read aligned
  | true =>
    change CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 1256, r, m⟩ _
    rv_block mapped
    rw [top]
    refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The setup of each move in the witness block. -/
private theorem pointWitness (last : Bool)
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) :
    CheckedArrives p
      ⟨btcdRV64OpcodeCheckSigBase + (if last then 1390 else 1272), r, m⟩ (fun t =>
        t.pc = btcdRV64OpcodeCheckSigBase + (if last then 1400 else 1282) ∧
        t.mem = m ∧ SignatureRegs r t.regs ∧
        t.regs 8 = sp + word (if last then 736 else 8) ∧
        t.regs 7 = sp + word (if last then 432 else 736) ∧
        t.regs 6 = sp + word (if last then 736 else 8) + word 256) := by
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rv_block mapped 1282
    rw [top]
    exact ⟨_, .refl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  rv_block mapped 1400
  rw [top]
  exact ⟨_, .refl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The offset of each move, and of the code after both. -/
def moveAt (w : Bool) (n : Nat) : Word :=
  btcdRV64OpcodeCheckSigBase + word ((if w then 1272 else 1728) + 118 * n)

/-- The first move starts at the return of the constructor. -/
theorem makerBack_eq (w : Bool) : makerBack w = moveAt w 0 := by
  cases w <;> rfl

/-- Each block moves the result to offset 736 of the frame and then to offset
432. -/
theorem moveMaker (last : Bool)
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig s.mem)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead sp 1104 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (write : Span p.writable sp 1104)
    (aligned : sp.toNat % 8 = 0) (pc : s.pc = moveAt w last.toNat) (top : s.regs 2 = sp) :
    CheckedArrives p s (fun t =>
      t.pc = moveAt w (last.toNat + 1) ∧
      t.mem = copyVerifier s.mem (sp + word (if last then 736 else 8))
        (sp + word (if last then 432 else 736)) 36 ∧ SignatureRegs s.regs t.regs) := by
  cases w with
  | false =>
    obtain ⟨t, path, tpc, rest⟩ := moveVerifier last mapped ex safe read write aligned
      (pc.trans (by cases last <;> rfl)) top
    exact ⟨t, path, tpc.trans (by cases last <;> rfl), rest⟩
  | true =>
    obtain ⟨u, path, entry, heap, regs, src, dst, stop⟩ := pointWitness last mapped ex top
    rw [show btcdRV64OpcodeCheckSigBase + (if last then 1390 else 1272) = s.pc from
      (pc.trans (by cases last <;> rfl)).symm] at path
    rw [← heap] at mapped
    have even (n : Nat) (off : n % 8 = 0) : (sp + word n).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    have fit : (if last then 432 else 736) + 288 ≤ 1104 := by cases last <;> decide
    have gap := safe.storeField _ _ fit
    obtain ⟨site, code⟩ : ∃ site, site =
        btcdRV64OpcodeCheckSigBase + (if last then 1400 else 1282) := ⟨_, rfl⟩
    have facts : Mapped site moveCode u.mem ∧ TextAccess p site moveCode.size ∧
        DisjointRead (sp + word (if last then 432 else 736)) 288 site moveCode.size := by
      subst code
      cases last
      · rw [moveCode_witness.1]
        exact ⟨region_mapped mapped 1282 108, ⟨by decide, region_span ex.2 (off := 1282)
          (len := 108) (by decide)⟩, region_apart gap (off := 1282) (len := 108) (by decide)⟩
      rw [moveCode_witness.2]
      exact ⟨region_mapped mapped 1400 108, ⟨by decide, region_span ex.2 (off := 1400)
        (len := 108) (by decide)⟩, region_apart gap (off := 1400) (len := 108) (by decide)⟩
    obtain ⟨img, access, gap⟩ := facts
    obtain ⟨v, trace, done, mem, saved⟩ := moveLoop img access gap
      (read.field _ 288 (by cases last <;> decide)) (write.field _ _ fit)
      (even _ (by cases last <;> decide)) (even _ (by cases last <;> decide))
      (entry.trans code.symm) src dst stop
    refine ⟨v, path.trans trace, ?_, ?_, regs.trans saved⟩
    · rw [done, code]
      cases last <;> rfl
    rw [mem, heap]

/-- Without an error the witness block finds the cache of the engine and goes on
to the call of Verify. -/
private theorem witnessReady
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (engine : readLE m (sp + 1096) 8 = vm) (access : Span p.readable vm 440)
    (align : vm.toNat % 8 = 0) (cache : readLE m (vm + 96) 8 ≠ 0) (nil : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 1508, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2032 ∧ t.mem = m ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 16 = vm ∧ t.regs 11 = readLE m (sp + 360) 8 ∧
      t.regs 13 = r 10 ∧ t.regs 14 = r 11) := by
  have link := Spend.rvSlot (off := 1096) (n := 8) read aligned (by decide) (by decide)
    (by decide)
  have size := Spend.rvSlot (off := 360) (n := 8) read aligned (by decide) (by decide)
    (by decide)
  rv_block mapped
  rw [ite_eq_left (by rw [beq_iff_eq]; exact nil)]
  rv_block mapped
  rw [top, engine]
  refine ⟨link, Spend.rvSlot access align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [bne_iff_ne]; exact cache)]
  rv_block mapped
  rw [top]
  refine ⟨size, ?_⟩
  rv_block mapped
  rw [ite_eq_left (by rw [beq_iff_eq]; exact nil)]
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- With an error the witness block goes on to the error test. -/
private theorem witnessFailed
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (engine : readLE m (sp + 1096) 8 = vm)
    (nil : r 10 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 1508, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 1978 ∧ t.mem = m ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 16 = vm ∧ t.regs 11 = readLE m (sp + 360) 8 ∧
      t.regs 13 = r 10 ∧ t.regs 14 = r 11) := by
  have link := Spend.rvSlot (off := 1096) (n := 8) read aligned (by decide) (by decide)
    (by decide)
  have size := Spend.rvSlot (off := 360) (n := 8) read aligned (by decide) (by decide)
    (by decide)
  rv_block mapped
  rw [ite_eq_right (by rw [beq_iff_eq]; exact nil)]
  rv_block mapped
  rw [top, engine]
  refine ⟨link, ?_⟩
  rv_block mapped
  rw [top]
  refine ⟨size, ?_⟩
  rv_block mapped
  rw [ite_eq_right (by rw [beq_iff_eq]; exact nil)]
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl⟩

/-- After both moves the error selects the call of Verify or the error test.
The witness block goes on only if the engine has a cache of signature hashes.
Without one it would compute the hashes here. -/
theorem inspectMaker (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (engine : readLE m (sp + 1096) 8 = vm) (access : Span p.readable vm 440)
    (align : vm.toNat % 8 = 0) (route : Route w vm m) :
    CheckedArrives p ⟨moveAt w 2, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + (if r 10 = 0 then 2032 else 1978) ∧
      t.mem = m ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 16 = vm ∧ t.regs 11 = readLE m (sp + 360) 8 ∧
      t.regs 13 = r 10 ∧ t.regs 14 = r 11) := by
  cases w with
  | false => exact engine ▸ inspectInterface mapped ex read aligned top
  | true =>
    by_cases nil : r 10 = 0
    · rw [ite_eq_left nil]
      exact witnessReady mapped ex read aligned top engine access align route.2.2 nil
    rw [ite_eq_right nil]
    exact witnessFailed mapped ex read aligned top engine nil

end BtcLean.Impl.ISA.RV64.Execute
