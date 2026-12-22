import RattleKeyReturn

/-!
  # Sixteen cycles in btcd's public key encoding check

  Checked claims:
  * The guard, two stores, flag tests and return preserve the measured caller layout.
  * Both error registers are zero at the caller's saved PC.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (DisjointRead)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites EncodingSkip EncodingReturned)

variable {p : RV64.Permissions} {s : State} {sp bits : Word}

/-- When the caller supplies the standard stack frame and clears the
two policy bits, the key checker returns nil after sixteen cycles. Its
only memory changes are the two spills in the encoding frame. -/
theorem key_encoding
    (mapped : Mapped btcdAMD64CheckPubKeyEncodingBase btcdAMD64CheckPubKeyEncoding s.mem)
    (ex : UserSpan p.executable btcdAMD64CheckPubKeyEncodingBase
      btcdAMD64CheckPubKeyEncoding.size)
    (read : UserSpan p.readable sp 72) (write : UserSpan p.writable sp 72)
    (aligned : sp.toNat % 8 = 0)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (slot : (s.regs 14 + 16).toNat % 8 = 0)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat)
    (pc : s.pc = btcdAMD64CheckPubKeyEncodingBase) (top : s.regs 4 = sp + 48)
    (access : UserSpan p.readable (s.regs 0) 4) (receiver : (s.regs 0).toNat % 4 = 0)
    (flags : readLE s.mem (s.regs 0) 4 = bits)
    (skip : EncodingSkip 252 ((bits.truncate 32).zeroExtend 64))
    (apart : DisjointRead sp 72 (s.regs 0) 4)
    (user : (readLE s.mem (sp + 48) 8).toNat < 2 ^ 47) :
    Segment p s (fun k t => k = 16 ∧ EncodingReturned p sp s t) := by
  obtain ⟨small, _, _, first, run, count, rfl⟩ :=
    encoding_entry (off := 252) (.inr ⟨rfl, rfl, rfl⟩) mapped ex pc top write aligned
      guard slot room
  have wordAt : readLE (encodingWrites s.mem sp s.regs) (s.regs 0) 4 = bits := by
    erw [encodingWrites, (apart.storeField 64 8 (by decide)).read_store,
      (apart.storeField 40 8 (by decide)).read_store, flags]
  obtain ⟨_, _, u, test, cycle, n, dest, rsp, g, fs, lo, hi, heap⟩ :=
    key_guard (r := encodingRegs s.regs sp) (f := .compare true (sp + 40) 40)
      (fs := s.fsBase) (Eval.preserve first mapped ex) ex access receiver wordAt skip
  have path := first.trans test
  have link : readLE u.mem (sp + 48) 8 = readLE s.mem (sp + 48) 8 := by
    rw [heap]
    exact encoding_link
  have bp : readLE u.mem (sp + 40) 8 = s.regs 5 := by
    rw [heap]
    exact encoding_bp
  obtain ⟨_, _, t, last, finish, ret, k, next, stack, saved, thread, seg, l, h, mem, ax, bx⟩ :=
    key_nil_exit (Eval.preserve path mapped ex) ex dest read rsp aligned (by rw [link]; exact user)
  exact ⟨small, _, t, path.trans last, Runs.append (Runs.append run cycle) finish,
    by rw [count, n, k],
    Returns.prepend path ret, next.trans link, stack, saved.trans bp, thread.trans g,
    seg.trans fs, l.trans lo, h.trans hi, ax, bx, mem.trans heap⟩

#assert_axioms key_encoding

end BtcLean.Impl.ISA.X86.Rattle
