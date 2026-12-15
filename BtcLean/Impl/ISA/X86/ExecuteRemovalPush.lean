import BtcLean.Impl.ISA.X86.ExecuteRemovalSave

/-!
  # The signature passed to pushEncoding

  Checked claims:
  * The checked removal prologue and CALL preserve the entire
    signature slice and push the real +48 return address.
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

/-- The call passes all three signature words in AX, BX and CX. -/
theorem callPattern
    (mapped : Mapped btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature m)
    (ex : UserSpan p.executable btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature.size)
    (write : UserSpan p.writable sp 8) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64RemoveSignatureBase + 34, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushEncodingBase ∧ t.regs 0 = r 7 ∧ t.regs 3 = r 6 ∧
      t.regs 1 = r 8 ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = storeLE 8 m sp (btcdAMD64RemoveSignatureBase + 48)) := by
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

/-- The checked removal method reaches the linked push encoder.
Its stores are exactly the original frame saves and the +48 link. -/
theorem enterPattern
    (mapped : Mapped btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature s.mem)
    (ex : UserSpan p.executable btcdAMD64RemoveSignatureBase btcdAMD64RemoveSignature.size)
    (write : UserSpan p.writable sp 104)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 64).toNat)
    (pc : s.pc = btcdAMD64RemoveSignatureBase) (top : s.regs 4 = sp + 64) :
    ∃ t, CheckedTrace p s t ∧ t.pc = btcdAMD64PushEncodingBase ∧
      t.regs 0 = s.regs 7 ∧ t.regs 3 = s.regs 6 ∧ t.regs 1 = s.regs 8 ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 56 ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.mem = storeLE 8 (savedProgram s.mem sp s.regs) sp (btcdAMD64RemoveSignatureBase + 48) := by
  obtain ⟨_, u, path, next, mem, ptr, len, cap, rsp, bp, g, seg, lo, hi⟩ :=
    removalSave (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex write guard room top
  rw [← pc] at path
  obtain ⟨_, t, tail, done, ax, bx, cx, top', bp', g', fs, lo', hi', heap⟩ :=
    callPattern (f := u.flags) (fs := u.fsBase) (Eval.preserve path mapped ex) ex
      (by simpa using write.field 0 8 (by decide)) rsp
  rw [← next] at tail
  rw [mem] at heap
  exact ⟨t, path.trans tail, done, ax.trans ptr, bx.trans len, cx.trans cap, top', bp'.trans bp,
    g'.trans g, fs.trans seg, lo'.trans lo, hi'.trans hi, heap⟩

end BtcLean.Impl.ISA.X86.Execute
