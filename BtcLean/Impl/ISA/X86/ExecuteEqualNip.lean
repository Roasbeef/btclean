import BtcLean.Impl.ISA.X86.ExecuteEqualCompare

/-!
  # Reusing the checked x86-64 pop for either comparison operand

  Checked claims:
  * Both nipN calls with index zero return the corresponding
    slice, the updated depth and an empty error interface.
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

/-- Each linked nipN call leaves the same frame layout, with the
caller-provided link and the current depth predecessor. -/
theorem equalNip {target : Word}
    (image : Mapped btcdAMD64NipNBase btcdAMD64NipN m)
    (code : UserSpan p.executable btcdAMD64NipNBase btcdAMD64NipN.size)
    (write : UserSpan p.writable sp 440) (frame : UserSpan p.readable sp 440)
    (read : UserSpan p.readable vm 440) (update : UserSpan p.writable vm 440)
    (array : UserSpan p.readable (StackPush.slot main d) 24)
    (apart : DisjointRead sp 440 vm 440) (item : DisjointRead sp 440 (StackPush.slot main d) 24)
    (top : r 4 = sp + 288) (bp : r 5 = sp + 400)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 280).toNat)
    (receiver : r 0 = vm + 288) (index : r 3 = 0)
    (head : SliceAt m (vm + 288) main (word (d + 1)) 1003) (bound : d < 1000)
    (slice : SliceAt m (StackPush.slot main d) ptr len capacity)
    (link : readLE m (sp + 288) 8 = target) (valid : target.toNat < 2 ^ 47) :
    Returns p ⟨btcdAMD64NipNBase, r, f, m, fs⟩ (fun t =>
      t.pc = target ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = sp + 400 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = nippedWith m sp vm (sp + 400) d ∧ t.regs 0 = ptr ∧ t.regs 3 = len ∧
      t.regs 1 = capacity ∧ t.regs 7 = 0 ∧ t.regs 6 = 0) := by
  have start := nipEntryWith (f := f) (fs := fs) (d := d) image code (missesText write code)
    write read apart top bp guard room receiver index
    (by simpa [BitVec.add_assoc] using head.2.1) bound
  exact nipWith image code (missesText write code) (missesText update code) read update array
    apart item.flip head slice link start
    (fun mapped top saved back => leaveNipWith mapped code frame top saved back valid)

end BtcLean.Impl.ISA.X86.Execute
