import BtcLean.Impl.ISA.X86.ExecuteCompactArgument

/-!
  # The CompactSize payload before the writer load

  Checked claims:
  * The two unsigned bounds and the selected stores agree on one writer site.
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

variable {s t : State}

/-- A checked count emission reaches its selected writer load with
the live incoming arguments and the exact scratch contents. -/
structure CompactFilled (p : Permissions) (s t : State) : Prop where
  /-- The comparisons and stores execute before the method load. -/
  trace : CheckedTrace p s t
  /-- The load belongs to the selected count arm. -/
  pc : t.pc = btcdAMD64WriteVarIntBufBase + compactSite (s.regs 7)
  /-- The three forms leave all registers except DX unchanged. -/
  regs : ∀ k, k ≠ 2 → t.regs k = s.regs k
  /-- The count store is the only memory change. -/
  mem : t.mem = compactBytes s.mem (s.regs 6) (s.regs 7)
  /-- The thread base survives. -/
  fs : t.fsBase = s.fsBase

/-- An eight-byte scratch slice handles each of the three widths for
a count below 2^32. No store requires natural alignment. -/
theorem compactFill
    (mapped : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf s.mem)
    (ex : UserSpan p.executable btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf.size)
    (write : UserSpan p.writable (s.regs 6) 8)
    (pc : s.pc = btcdAMD64WriteVarIntBufBase + 33)
    (len : s.regs 8 = 8) (cap : s.regs 9 = 8) (limit : (s.regs 7).toNat < 2 ^ 32) :
    ∃ t, CompactFilled p s t := by
  obtain ⟨_, u, test, site, regs, same, fs⟩ :=
    compactTest (r := s.regs) (f := s.flags) (fs := s.fsBase) mapped ex
  rw [← pc] at test
  have atSite : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf u.mem :=
    same.symm ▸ mapped
  rw [← regs] at write len cap limit site
  unfold compactArm at site
  split_ifs at site with small medium
  · obtain ⟨_, t, run, next, kept, mem, tls⟩ :=
      compactShort (f := u.flags) (fs := u.fsBase) atSite ex write len
    rw [← site] at run
    refine ⟨t, test.trans run, ?_, fun k _ => congrFun (kept.trans regs) k,
      ?_, tls.trans fs⟩
    · rw [← regs, compactSite, ite_eq_left small, next]
    rw [← same, ← regs, compactBytes, ite_eq_left small, mem]
  · obtain ⟨_, t, run, next, kept, mem, tls⟩ :=
      compactMedium (f := u.flags) (fs := u.fsBase) atSite ex write len cap
    rw [← site] at run
    refine ⟨t, test.trans run, ?_, fun k _ => congrFun (kept.trans regs) k,
      ?_, tls.trans fs⟩
    · rw [← regs, compactSite, ite_eq_right small, ite_eq_left medium, next]
    rw [← same, ← regs, compactBytes, ite_eq_right small, ite_eq_left medium, mem]
  obtain ⟨_, t, run, next, changed, mem, tls⟩ :=
    compactWide (f := u.flags) (fs := u.fsBase) atSite ex write len cap limit
  rw [← site] at run
  refine ⟨t, test.trans run, ?_, ?_, ?_, tls.trans fs⟩
  · rw [← regs, compactSite, ite_eq_right small, ite_eq_right medium, next]
  · intro k ne
    simp [changed, regs, put, ne]
  rw [← same, ← regs, compactBytes, ite_eq_right small, ite_eq_right medium, mem]

end BtcLean.Impl.ISA.X86.Execute
