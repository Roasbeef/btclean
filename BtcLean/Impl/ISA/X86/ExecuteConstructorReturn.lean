import BtcLean.Impl.ISA.X86.ExecuteConstructorBuild

/-!
  # The x86-64 constructor's checked return

  Checked claims:
  * The two paths restore the actual caller and return to CHECKSIG
    with the measured output, popped link and original interface.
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

variable {s t u v : State}


/-- The local copies and the output leave the saved base pointer
and return link between their respective write regions. -/
theorem constructorResult_links (m : Memory) (sp : Word) (ok : Bool) :
    readLE (constructorResult m sp ok) (sp + 392) 8 = readLE m (sp + 392) 8 ∧
    readLE (constructorResult m sp ok) (sp + 400) 8 = readLE m (sp + 400) 8 := by
  have obj := constructorResult_framed m sp ok
  have scratch := localCopies_framed m sp
  unfold Framed at obj scratch
  simp (disch := exact DisjointRead.atOffsets sp (by decide)) only [obj, scratch, true_and]

/-- The same constructor activation whose parser returned at +143
now returns at the opcode's +2010 link on either result. -/
theorem constructorReturn
    (code : Mapped btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier s.mem)
    (ex : UserSpan p.executable btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier.size)
    (pc : s.pc = btcdAMD64NewBaseSigVerifierBase + 143) (top : s.regs 4 = sp)
    (read : UserSpan p.readable sp 696) (write : UserSpan p.writable sp 696)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (link : readLE s.mem (sp + 400) 8 = btcdAMD64OpcodeCheckSigBase + 2010)
    (nil : s.regs 0 = 0 → s.regs 3 = 0) :
    ∃ t, Returns p s (· = t) ∧ t.pc = btcdAMD64OpcodeCheckSigBase + 2010 ∧
      t.mem = constructorResult s.mem sp (decide (s.regs 0 = 0)) ∧
      t.regs 4 = sp + 408 ∧ t.regs 5 = readLE s.mem (sp + 392) 8 ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = s.regs 0 ∧ t.regs 3 = s.regs 3 := by
  let ok := decide (s.regs 0 = 0)
  obtain ⟨u, run, done, mem, stack, thread, seg, l, h, ax, bx⟩ :=
    buildObject code ex pc top read write lo hi
  obtain ⟨bp, saved⟩ := constructorResult_links s.mem sp ok
  rw [← mem] at bp saved
  obtain ⟨before, t, path, fetched, jump, next, rsp, frame, g, fs, low, high, heap, tag, data⟩ :=
    returnConstructor (f := u.flags) (fs := u.fsBase) ok (Eval.preserve run code ex)
      ex read stack (saved.trans link)
  rw [← done] at path
  refine ⟨t, Returns.prepend run ⟨before, t, path, fetched, jump, rfl⟩, next, heap.trans mem,
    rsp, frame.trans bp, g.trans thread, fs.trans seg, low.trans l, high.trans h, ?_⟩
  rw [tag, data, ax, bx]
  by_cases zero : s.regs 0 = 0
  · rw [ite_eq_left (show ok = true from decide_eq_true zero),
      ite_eq_left (show ok = true from decide_eq_true zero)]
    exact ⟨zero.symm, (nil zero).symm⟩
  rw [show ok = false from decide_eq_false zero]
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
