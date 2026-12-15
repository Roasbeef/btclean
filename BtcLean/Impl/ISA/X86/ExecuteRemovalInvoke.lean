import BtcLean.Impl.ISA.X86.ExecuteRemovalCall

/-!
  # The checked call to removeSignature

  Checked claims:
  * Both arguments come from the embedded receiver that the base
    verifier received. The frame preserves the incoming return address.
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

/-- The reached call preserves the complete program and signature
headers and changes only the three explicit stack words. -/
structure RemovalInvocation (p : Permissions) (sp : Word) (s t : State) : Prop where
  /-- The base method ran up to the linked removal entry. -/
  trace : CheckedTrace p s t
  /-- The call selected removeSignature. -/
  pc : t.pc = btcdAMD64RemoveSignatureBase
  /-- The first three registers supply the program. -/
  program : t.regs 0 = readLE s.mem (s.regs 0 + 80) 8 ∧
    t.regs 3 = readLE s.mem (s.regs 0 + 88) 8 ∧ t.regs 1 = readLE s.mem (s.regs 0 + 96) 8
  /-- The next three registers supply the complete signature. -/
  signature : t.regs 7 = readLE s.mem (s.regs 0 + 8) 8 ∧
    t.regs 6 = readLE s.mem (s.regs 0 + 16) 8 ∧ t.regs 8 = readLE s.mem (s.regs 0 + 24) 8
  /-- The stack, goroutine and zero vector survive the branch. -/
  stack : t.regs 4 = sp ∧ t.regs 5 = sp + 160 ∧ t.regs 14 = s.regs 14 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47
  /-- The call pushed its link below the two earlier stores. -/
  mem : t.mem = storeLE 8 (removalSaved s.mem sp (s.regs 5) (s.regs 0)) sp
    (btcdAMD64BaseSigVerifierVerifyBase + 69)

/-- The new BP, receiver spill and return link fit in the 184-byte area. -/
theorem RemovalInvocation.frame (step : RemovalInvocation p sp s t) :
    Framed s.mem t.mem sp 184 := by
  intro a n gap
  have link : DisjointRead sp 8 a n := by simpa using gap.storeField 0 8 (by decide)
  erw [step.mem, link.read_store, removalSaved, (gap.storeField 176 8 (by decide)).read_store,
    (gap.storeField 160 8 (by decide)).read_store]

/-- The checked guard and six reads reach the linked signature
removal routine on the original receiver's two slices. -/
theorem invokeRemoval
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify s.mem)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 184)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 136).toNat)
    (pc : s.pc = btcdAMD64BaseSigVerifierVerifyBase)
    (top : s.regs 4 = sp + 168)
    (read : UserSpan p.readable (s.regs 0) 112)
    (apart : DisjointRead sp 184 (s.regs 0) 112) :
    ∃ t, RemovalInvocation p sp s t := by
  obtain ⟨_, u, start, next, addr, rsp, bp, g, seg, lo, hi, mem⟩ := removalStart
    (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex write guard room top
  rw [← pc] at start
  obtain ⟨_, t, finish, after, a, b, c, d, e, h, top', bp', g', seg', lo', hi', heap⟩ :=
    removalCall (r := u.regs) (f := u.flags) (fs := u.fsBase) (sp := sp)
      (Eval.preserve start mapped ex) ex (by simpa using write.field 0 8 (by decide))
      (by rw [addr]; exact read) rsp
  rw [← next] at finish
  have same (offset : Nat) (small : offset + 8 ≤ 112) :
      readLE u.mem (u.regs 0 + word offset) 8 =
        readLE s.mem (s.regs 0 + word offset) 8 := by
    have gap := apart.field offset 8 small
    erw [addr, mem, removalSaved, (gap.storeField 176 8 (by decide)).read_store,
      (gap.storeField 160 8 (by decide)).read_store]
  refine ⟨t, start.trans finish, after, ⟨a.trans (same 80 (by decide)),
    b.trans (same 88 (by decide)), c.trans (same 96 (by decide))⟩,
    ⟨d.trans (same 8 (by decide)), e.trans (same 16 (by decide)), h.trans (same 24 (by decide))⟩,
    ⟨top', bp'.trans bp, g'.trans g, seg'.trans seg, lo'.trans lo, hi'.trans hi⟩, ?_⟩
  rw [heap, mem]

end BtcLean.Impl.ISA.X86.Execute
