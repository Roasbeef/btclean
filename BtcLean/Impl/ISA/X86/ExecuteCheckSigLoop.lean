import BtcLean.Impl.ISA.X86.ExecuteCheckSigClear

/-!
  # The x86-64 legacy verifier clear loops

  Checked claims:
  * Four checked iterations and two tail stores stay within each 288-byte object.
  * The two sites have the same 37 bytes and leave the signature registers intact.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t : State} {site : Word} {i : Nat}

private def ClearPoint (s : State) (sp site : Word) (i : Nat) (t : State) : Prop :=
  t.pc = (if i < 4 then site else site + 28) ∧
  VerifierRegs s.regs t.regs ∧ t.fsBase = s.fsBase ∧
  t.regs 2 = sp + word (64 * i) ∧ t.regs 10 = word (4 - i) ∧
  Framed s.mem t.mem sp 256

private theorem advance (point : ClearPoint s sp site i t) (below : i < 4)
    (mapped : Mapped site verifierCode s.mem)
    (ex : UserSpan p.executable site verifierCode.size)
    (write : UserSpan p.writable sp 256) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ v, CheckedTrace p t v ∧ ClearPoint s sp site (i + 1) v := by
  obtain ⟨pc, regs, tls, dst, counter, frame⟩ := point
  rw [ite_eq_left below] at pc
  have fit : 64 * i + 64 ≤ 256 := by omega
  obtain ⟨_, v, trace, next, kept, base, ptr, count, group⟩ :=
    clearVerifierGroup (r := t.regs) (f := t.flags) (fs := t.fsBase)
      (frame.mapped (missesText write ex) mapped) ex (write.field (64 * i) 64 fit)
      dst (regs.1.2.2.2.1.trans lo) (regs.1.2.2.2.2.1.trans hi) i below counter
  rw [show site + 0 = site from BitVec.add_zero site, ← pc] at trace
  refine ⟨v, trace, next, regs.trans kept, base.trans tls, ?_, count, ?_⟩
  · rw [ptr, Nat.mul_succ, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  intro a n gap
  exact (group a n (gap.storeField (64 * i) 64 fit)).trans (frame a n gap)

/-- The common loop and final two stores cover 288 bytes and
preserve both argument slices. -/
theorem clearVerifierLoop (code : Mapped site verifierCode s.mem)
    (exec : UserSpan p.executable site verifierCode.size)
    (resume : (site + 37).toNat < 2 ^ 47)
    (write : UserSpan p.writable sp 288) (pc : s.pc = site)
    (dst : s.regs 2 = sp) (count : s.regs 10 = 4)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ v, CheckedTrace p s v ∧ v.pc = site + 37 ∧ VerifierRegs s.regs v.regs ∧
      v.fsBase = s.fsBase ∧ Framed s.mem v.mem sp 288 := by
  have head : UserSpan p.writable sp 256 := by simpa using write.field 0 256 (by decide)
  have init : ClearPoint s sp site 0 s := by
    refine ⟨pc, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩,
      rfl, ?_, count, fun _ _ _ => rfl⟩
    simp [dst, word]
  obtain ⟨t, path, addr, regs, tls, ptr, _, frame⟩ :=
    Core.Copy.run (rel := CheckedStep p) (n := 4) (ClearPoint s sp site) s init
      (fun _ small _ point => advance point small code exec head lo hi)
  obtain ⟨_, v, step, done, keep, fs, last⟩ :=
    clearEnd (r := t.regs) (f := t.flags) (fs := t.fsBase)
      (frame.mapped (missesText head exec) code) exec resume
      (write.field 256 32 (by decide)) ptr
      (regs.1.2.2.2.1.trans lo) (regs.1.2.2.2.2.1.trans hi)
  change t.pc = site + 28 at addr
  rw [← addr] at step
  refine ⟨v, path.trans step, done, keep.symm ▸ regs, fs.trans tls, ?_⟩
  intro a n gap
  exact (last a n (gap.storeField 256 32 (by decide))).trans
    (frame a n (by simpa using gap.storeField 0 256 (by decide)))

/-- At either linked site the loop runs four times and reaches the
instruction following the tail stores with all inputs preserved. -/
theorem clearObject (mapped : Mapped btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
    (chosen : site = btcdAMD64OpcodeCheckSigBase + 475 ∨
      site = btcdAMD64OpcodeCheckSigBase + 1935)
    (write : UserSpan p.writable sp 288) (pc : s.pc = site)
    (dst : s.regs 2 = sp) (count : s.regs 10 = 4)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0) :
    ∃ v, CheckedTrace p s v ∧ v.pc = site + 37 ∧ SignatureRegs s.regs v.regs ∧
      v.fsBase = s.fsBase ∧ Framed s.mem v.mem sp 288 := by
  have facts : Mapped site verifierCode s.mem ∧ UserSpan p.executable site verifierCode.size ∧
      (site + 37).toNat < 2 ^ 47 := by
    rcases chosen with rfl | rfl
    · rw [verifierCode_eq.1]
      exact ⟨region_mapped mapped _ _, ex.field 475 37 (by decide +kernel), by decide⟩
    rw [verifierCode_eq.2]
    exact ⟨region_mapped mapped _ _, ex.field 1935 37 (by decide +kernel), by decide⟩
  obtain ⟨code, exec, resume⟩ := facts
  obtain ⟨v, path, done, keep, fs, frame⟩ :=
    clearVerifierLoop code exec resume write pc dst count lo hi
  exact ⟨v, path, done, keep.1, fs, frame⟩

end BtcLean.Impl.ISA.X86.Execute
