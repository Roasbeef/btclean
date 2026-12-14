import BtcLean.Impl.ISA.X86.ExecuteHashPop

/-!
  # The x86-64 hash helper at the allocation boundary

  Checked claims:
  * The top slice returned by nipN supplies all three saved words
    before the checked call to runtime.newobject.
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
  {sp vm fs main ptr len cap : Word} {d : Nat}

/-- The handler changes its stack frame and the main depth field,
then spills the original slice words and allocation return link. -/
def hashOutput (m : Memory) (sp bp vm ptr len cap : Word) (d : Nat) : Memory :=
  hashRequest (nippedWith (hashStores m sp bp vm) sp vm (sp + 392) d) sp ptr len cap

/-- The linked handler calls newobject with the type pointer at
0x9cfc40 after saving the slice actually popped from the main stack. -/
structure HashBeforeNew (p : Permissions) (sp vm ptr len cap : Word) (d : Nat)
    (s out : State) : Prop where
  /-- The checked path includes nipN's return to the same handler. -/
  via : ∃ t, HashPopped p sp vm ptr len cap d s t ∧ CheckedTrace p t out
  /-- The next PC is the allocator entry. -/
  pc : out.pc = btcdAMD64NewObjectBase
  /-- The allocator return address is at the top of the stack. -/
  top : out.regs 4 = sp + 288
  /-- BP still points to the saved dispatcher frame. -/
  base : out.regs 5 = sp + 392
  /-- The goroutine pointer is unchanged. -/
  thread : out.regs 14 = s.regs 14
  /-- The FS base is unchanged. -/
  tls : out.fsBase = s.fsBase
  /-- The low half of XMM15 is unchanged. -/
  lo : out.regs 46 = s.regs 46
  /-- The high half of XMM15 is unchanged. -/
  hi : out.regs 47 = s.regs 47
  /-- The first argument is the RIP-relative descriptor address. -/
  arg : out.regs 0 = 0x9cfc40
  /-- The saved words agree with the slice returned by nipN. -/
  memory : out.mem = hashOutput s.mem sp (s.regs 5) vm ptr len cap d

/-- The linked successful pop is followed by the allocation call
with exactly the returned slice, including its original capacity. -/
theorem HashPopped.allocate {s t : State} (pop : HashPopped p sp vm ptr len cap d s t)
    (mapped : Mapped btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160 s.mem)
    (ex : UserSpan p.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size)
    (write : UserSpan p.writable sp 448) :
    ∃ out, HashBeforeNew p sp vm ptr len cap d s out := by
  obtain ⟨_, addr, top, bp, g, seg, lo, hi, mem, src, size, room, ok, _⟩ := id pop
  have code := Eval.preserve pop.trace mapped ex
  obtain ⟨_, out, trace, pc, rsp, base, thread, tls, l, h, arg, after⟩ :=
    hashAllocate (f := t.flags) (fs := t.fsBase) code ex (missesText write ex) write top ok
  rw [← addr] at trace
  rw [src, size, room, mem] at after
  exact ⟨out, ⟨t, pop, trace⟩, pc, rsp, base.trans bp, thread.trans g,
    tls.trans seg, l.trans lo, h.trans hi, arg, after⟩

end BtcLean.Impl.ISA.X86.Execute
