import RattleEncodingEntry

/-!
  # The two actual nil-error epilogues of the signature checker

  The two paths clear the interface words, restore the caller's
  stack and frame pointers and use the stack for the return target.
  The last Rattle cycle decodes the same RET as the checked step.

  Checked claims:
  * The prefix of each epilogue prepares the same caller frame.
  * One checked RET finishes the five cycles at the saved caller PC.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}

/-- The two nil-error epilogues restore RBP and RSP and return
zero in both words of the Go error interface. -/
def NilExit (s : State) (sp : Word) (t : State) : Prop :=
  t.pc = readLE s.mem (sp + 48) 8 ∧ t.regs 4 = sp + 56 ∧
    t.regs 5 = readLE s.mem (sp + 40) 8 ∧ t.regs 14 = s.regs 14 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
    t.mem = s.mem ∧ t.regs 0 = 0 ∧ t.regs 3 = 0

private def BeforeRet (s : State) (sp : Word) (k : Nat) (t : State) : Prop :=
  k = 4 ∧
    (t.pc = btcdAMD64CheckSignatureEncodingBase + 1322 ∨
      t.pc = btcdAMD64CheckSignatureEncodingBase + 1332) ∧
    t.regs 4 = sp + 48 ∧ t.regs 5 = readLE s.mem (sp + 40) 8 ∧ t.regs 14 = s.regs 14 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
    t.mem = s.mem ∧ t.regs 0 = 0 ∧ t.regs 3 = 0

private theorem prepare
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding s.mem)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (pc : s.pc = btcdAMD64CheckSignatureEncodingBase + 1313 ∨
      s.pc = btcdAMD64CheckSignatureEncodingBase + 1323)
    (read : UserSpan p.readable sp 72) (top : s.regs 4 = sp) (aligned : sp.toNat % 8 = 0) :
    Segment p s (BeforeRet s sp) := by
  obtain ⟨site, r, f, m, fs⟩ := s
  dsimp only at pc top mapped
  rcases pc with rfl | rfl
  · rattle_block mapped 1322
    simp only [top, BitVec.reduceAdd]
    refine ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide), ?_⟩
    exact Segment.stop (by dsimp only; decide)
      ⟨rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rattle_block mapped 1332
    simp only [top, BitVec.reduceAdd]
    refine ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide), ?_⟩
    exact Segment.stop (by dsimp only; decide)
      ⟨rfl, .inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem last_ret {off : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (dec : decodeAt btcdAMD64CheckSignatureEncoding off = some (.ret, 1))
    (valid : rowOK btcdAMD64CheckSignatureEncoding off 1 .ret = true)
    (span : UserSpan p.readable (r 4) 8) (aligned : (r 4).toNat % 8 = 0)
    (target : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    let u : State := ⟨btcdAMD64CheckSignatureEncodingBase + word off, r, f, m, fs⟩
    Segment p u (fun k t => k = 1 ∧ Returns p u (· = t) ∧ t =
      { u with pc := readLE m (r 4) 8, regs := put r 4 (r 4 + 8) }) := by
  intro u
  let v := { u with pc := readLE m (r 4) 8, regs := put r 4 (r 4 + 8) }
  have exec : execute .ret 1 u = some v := rfl
  have checked := checked_of_decodeAt mapped ex dec span exec target
  refine Segment.row mapped ex dec valid span ⟨aligned, trivial⟩ exec ?_
  exact Segment.stop target ⟨rfl, ⟨u, v, .refl, fetch_of_decodeAt mapped dec, checked, rfl⟩, rfl⟩

/-- Each linked nil epilogue takes five cycles, executes a checked RET
and reaches the same endpoint as the processor for every choice. -/
theorem signature_nil_exit
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding s.mem)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (pc : s.pc = btcdAMD64CheckSignatureEncodingBase + 1313 ∨
      s.pc = btcdAMD64CheckSignatureEncodingBase + 1323)
    (read : UserSpan p.readable sp 72) (top : s.regs 4 = sp) (aligned : sp.toNat % 8 = 0)
    (target : (readLE s.mem (sp + 48) 8).toNat < 2 ^ 47) :
    Segment p s (fun k t => k = 5 ∧ Returns p s (· = t) ∧ NilExit s sp t) := by
  obtain ⟨user, _, ⟨site, r, f, m, fs⟩, path, run, count, atRet, stack, bp, g, tls,
    lo, hi, heap, zero, err⟩ := prepare mapped ex pc read top aligned
  dsimp only at atRet stack bp g tls lo hi heap zero err
  subst m
  have last (off : Nat) (dec : decodeAt btcdAMD64CheckSignatureEncoding off = some (.ret, 1))
      (valid : rowOK btcdAMD64CheckSignatureEncoding off 1 .ret = true) :=
    last_ret (r := r) (f := f) (fs := fs) mapped ex dec valid
      (by rw [stack]; exact Spend.xSlot read (by decide))
      (by rw [stack]; exact frame_slot aligned (by decide)) (by rw [stack]; exact target)
  have done :
      let u : State := ⟨site, r, f, s.mem, fs⟩
      Segment p u (fun k t => k = 1 ∧ Returns p u (· = t) ∧ t =
        { u with pc := readLE s.mem (r 4) 8, regs := put r 4 (r 4 + 8) }) := by
    rcases atRet with rfl | rfl
    · exact last 1322 (by decide +kernel) (by decide +kernel)
    exact last 1332 (by decide +kernel) (by decide +kernel)
  obtain ⟨_, _, _, endPath, endRun, steps, ret, rfl⟩ := done
  refine ⟨user, _, _, path.trans endPath, run.append endRun, by rw [count, steps],
    Returns.prepend path ret, ?_⟩
  simp (config := { decide := true }) only [NilExit, put_apply, stack, bp, g, tls, lo, hi, zero, err, BitVec.add_assoc,
    BitVec.reduceAdd, ↓reduceIte, and_self]
  exact ⟨trivial, rfl, trivial⟩

#assert_axioms signature_nil_exit

end BtcLean.Impl.ISA.X86.Rattle
