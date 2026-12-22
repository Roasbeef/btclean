import BtcLean.Impl.ISA.X86.ExecuteEncodingFlags

/-!
  # The two linked x86-64 encoding check bodies

  Checked claims:
  * Each routine reaches its nil-error epilogue through the actual
    stack guard and the flag tests in the linked body.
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

variable {site : Word} {code : Array (BitVec 8)} {off : Nat}

/-- Each encoding checker supplies its own matching prologue and epilogue. -/
theorem EncodingSite.regions (which : EncodingSite site code off)
    (mapped : Mapped site code m) (ex : UserSpan p.executable site code.size) :
    Mapped (site + 10) encodingCode m ∧ UserSpan p.executable (site + 10) encodingCode.size ∧
    (site + 10 + 15).toNat < 2 ^ 47 ∧
    Mapped (site + word off) encodingTail m ∧
    UserSpan p.executable (site + word off) encodingTail.size := by
  rcases which with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨?_, ex.field 10 15 (by decide +kernel), by decide, ?_,
      ex.field 1313 10 (by decide +kernel)⟩
    · rw [encodingCode_eq.1]
      exact region_mapped mapped _ _
    rw [encodingTail_eq.1]
    exact region_mapped mapped _ _
  refine ⟨?_, ex.field 10 15 (by decide +kernel), by decide, ?_,
    ex.field 252 10 (by decide +kernel)⟩
  · rw [encodingCode_eq.2]
    exact region_mapped mapped _ _
  rw [encodingTail_eq.2]
  exact region_mapped mapped _ _

/-- The shared stack setup reads the original four-byte receiver
word and retains all four argument registers across the two spills. -/
theorem EncodingSite.load {bits : Word}
    (which : EncodingSite site code off)
    (mapped : Mapped site code s.mem) (ex : UserSpan p.executable site code.size)
    (write : UserSpan p.writable sp 72)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat)
    (pc : s.pc = site) (top : s.regs 4 = sp + 48)
    (access : UserSpan p.readable (s.regs 0) 4) (flags : readLE s.mem (s.regs 0) 4 = bits)
    (apart : DisjointRead sp 72 (s.regs 0) 4) :
    ∃ v, CheckedTrace p s v ∧ v.pc = site + 25 ∧ v.regs 4 = sp ∧
      v.regs 2 = (bits.truncate 32).zeroExtend 64 ∧ v.regs 0 = s.regs 0 ∧
      v.regs 3 = s.regs 3 ∧ v.regs 1 = s.regs 1 ∧ v.regs 7 = s.regs 7 ∧
      v.regs 5 = sp + 40 ∧ v.regs 14 = s.regs 14 ∧ v.fsBase = s.fsBase ∧
      v.regs 46 = s.regs 46 ∧ v.regs 47 = s.regs 47 ∧ v.mem = encodingWrites s.mem sp s.regs := by
  obtain ⟨_, u, path, enter, regs, tls, mem⟩ := which.enter (r := s.regs)
    (f := s.flags) (fs := s.fsBase) mapped ex guard (by rw [top]; exact room)
  rw [← pc] at path
  obtain ⟨head, fetch, user, _⟩ := which.regions mapped ex
  obtain ⟨_, v, writes, next, stack, value, vm, ptr, count, cap, fp, g, fs, lo, hi, heap⟩ :=
    encodingStartWith (bits := bits) (r := u.regs) (f := u.flags) (fs := u.fsBase) (m := u.mem)
      (by rw [mem]; exact head) fetch user write (by rw [regs]; exact top)
      (by rw [regs]; exact access) (by rw [mem, regs]; exact flags)
      (by rw [regs]; exact apart)
  rw [show site + 10 + 0 = site + 10 from BitVec.add_zero _, ← enter] at writes
  have steps := path.trans writes
  rw [BitVec.add_assoc] at next
  change v.pc = site + 25 at next
  refine ⟨v, steps, next, stack, value, ?_⟩
  rw [vm, ptr, count, cap, fp, g, fs, lo, hi, heap, regs, tls, mem]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The checked load uses the caller's receiver after two stack stores.
When the tested bits are clear neither method reads its operand. -/
theorem EncodingSite.pathWith {bits : Word}
    (which : EncodingSite site code off)
    (mapped : Mapped site code s.mem) (ex : UserSpan p.executable site code.size)
    (write : UserSpan p.writable sp 72)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat)
    (pc : s.pc = site) (top : s.regs 4 = sp + 48)
    (access : UserSpan p.readable (s.regs 0) 4) (flags : readLE s.mem (s.regs 0) 4 = bits)
    (skip : EncodingSkip off ((bits.truncate 32).zeroExtend 64))
    (apart : DisjointRead sp 72 (s.regs 0) 4) :
    ∃ t, CheckedTrace p s t ∧ t.pc = site + word off ∧ t.regs 4 = sp ∧
      t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧
      t.regs 47 = s.regs 47 ∧ t.mem = encodingWrites s.mem sp s.regs := by
  obtain ⟨v, steps, next, stack, value, _, _, _, _, _, g, fs, lo, hi, heap⟩ :=
    which.load mapped ex write guard room pc top access flags apart
  obtain ⟨_, t, last, exit, equal, seg, same⟩ :=
    which.skip (r := v.regs) (f := v.flags) (fs := v.fsBase)
      (Eval.preserve steps mapped ex) ex (by rw [value]; exact skip)
  rw [← next] at last
  refine ⟨t, steps.trans last, exit, ?_⟩
  rw [equal, seg, same, stack, g, fs, lo, hi, heap]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both helpers skip the encoding checks on the all-zero receiver word. -/
theorem EncodingSite.path (which : EncodingSite site code off)
    (mapped : Mapped site code s.mem) (ex : UserSpan p.executable site code.size)
    (write : UserSpan p.writable sp 72)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat)
    (pc : s.pc = site) (top : s.regs 4 = sp + 48)
    (access : UserSpan p.readable (s.regs 0) 4) (flags : readLE s.mem (s.regs 0) 4 = 0)
    (apart : DisjointRead sp 72 (s.regs 0) 4) :
    ∃ t, CheckedTrace p s t ∧ t.pc = site + word off ∧ t.regs 4 = sp ∧
      t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧
      t.regs 47 = s.regs 47 ∧ t.mem = encodingWrites s.mem sp s.regs :=
  which.pathWith mapped ex write guard room pc top access flags
    ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩ apart

end BtcLean.Impl.ISA.X86.Execute
