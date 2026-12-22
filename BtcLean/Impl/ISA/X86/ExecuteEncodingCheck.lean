import BtcLean.Impl.ISA.X86.ExecuteEncodingPath

/-!
  # The two checked x86-64 encoding returns

  Checked claims:
  * With the tested bits clear, the linked code returns nil and
    preserves the caller outside its two eight-byte stores.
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

/-- The returned encoding check links back to its actual caller. -/
def EncodingReturned (p : Permissions) (sp : Word) (s t : State) : Prop :=
  Returns p s (· = t) ∧ t.pc = readLE s.mem (sp + 48) 8 ∧ t.regs 4 = sp + 56 ∧
    t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧
    t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
    t.mem = encodingWrites s.mem sp s.regs

/-- The two stack stores are confined to the checked interval. -/
theorem EncodingReturned.frame (ret : EncodingReturned p sp s t) :
    Framed s.mem t.mem sp 72 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, mem⟩ := ret
  rw [mem]
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Both checks follow the nil-error return path with the tested bits clear,
independently of signature and key contents. -/
theorem EncodingSite.checkedWith {bits : Word}
    (which : EncodingSite site code off)
    (mapped : Mapped site code s.mem) (ex : UserSpan p.executable site code.size)
    (read : UserSpan p.readable sp 72) (write : UserSpan p.writable sp 72)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat)
    (pc : s.pc = site) (top : s.regs 4 = sp + 48)
    (access : UserSpan p.readable (s.regs 0) 4) (flags : readLE s.mem (s.regs 0) 4 = bits)
    (skip : EncodingSkip off ((bits.truncate 32).zeroExtend 64))
    (apart : DisjointRead sp 72 (s.regs 0) 4)
    (user : (readLE s.mem (sp + 48) 8).toNat < 2 ^ 47) :
    ∃ t, EncodingReturned p sp s t := by
  obtain ⟨u, path, dest, rsp, g, fs, lo, hi, heap⟩ :=
    which.pathWith mapped ex write guard room pc top access flags skip apart
  obtain ⟨_, _, _, body, fetch⟩ := which.regions (Eval.preserve path mapped ex) ex
  have link : readLE u.mem (sp + 48) 8 = readLE s.mem (sp + 48) 8 := by
    simp (disch := decide) only [heap, encodingWrites, DisjointRead.read_field]
  have base : readLE u.mem (sp + 40) 8 = s.regs 5 := by
    simp (disch := decide) only [heap, encodingWrites, DisjointRead.read_field, Scan.read_eight]
  obtain ⟨before, t, last, op, step, pc, top, bp, th, tls, l, h, mem, ax, bx⟩ :=
    encodingReturn (r := u.regs) (f := u.flags) (fs := u.fsBase) body fetch read rsp
      (by rw [link]; exact user)
  rw [show site + word off + 0 = site + word off from BitVec.add_zero _, ← dest] at last
  exact ⟨t, ⟨before, t, path.trans last, op, step, rfl⟩, pc.trans link, top, bp.trans base,
    th.trans g, tls.trans fs, l.trans lo, h.trans hi, ax, bx, mem.trans heap⟩

/-- The all-zero word also returns nil and restores the parser frame. -/
theorem EncodingSite.checked (which : EncodingSite site code off)
    (mapped : Mapped site code s.mem) (ex : UserSpan p.executable site code.size)
    (read : UserSpan p.readable sp 72) (write : UserSpan p.writable sp 72)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat)
    (pc : s.pc = site) (top : s.regs 4 = sp + 48)
    (access : UserSpan p.readable (s.regs 0) 4) (flags : readLE s.mem (s.regs 0) 4 = 0)
    (apart : DisjointRead sp 72 (s.regs 0) 4)
    (user : (readLE s.mem (sp + 48) 8).toNat < 2 ^ 47) :
    ∃ t, EncodingReturned p sp s t :=
  which.checkedWith mapped ex read write guard room pc top access flags
    ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩ apart user

end BtcLean.Impl.ISA.X86.Execute
