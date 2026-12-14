import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.X86.EvalHashClear

/-!
  # The x86-64 SHA-256 constructor input

  Both the call target and the pushed link are computed from
  the checked EvalScript bytes. The repeated store zeroes only
  the context. The handler then pushes its own eight-byte link.

  Checked claims:
  * The mapped SHA-256 constructor receives the zeroed object
    in RDI and the original top-slot address survives in R13.
  * The direction flag is still clear and the link is readable.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {buf : Word} {u : State}

/-- The checked linked constructor invocation, before any SHA work. -/
structure Constructor (p : Permissions) (bias sp : Word) (s t : State) : Prop where
  /-- The checked path starts before the context clear. -/
  path : CheckedTrace p s t
  /-- The direct CALL reaches the linked constructor symbol. -/
  pc : t.pc = bias + coreAMD64Sha256CtorBase
  /-- The whole linked constructor is mapped. -/
  image : Mapped t.pc coreAMD64Sha256Ctor t.mem
  /-- Every constructor byte is executable in user mode. -/
  exec : UserSpan p.executable t.pc coreAMD64Sha256Ctor.size
  /-- The FS base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The callee stack pointer addresses the pushed link. -/
  top : t.regs 4 = sp - 8
  /-- The incoming pointer meets SysV alignment. -/
  aligned : (sp - 8).toNat % 16 = 8
  /-- The caller link is readable. -/
  read : UserSpan p.readable (sp - 8) 8
  /-- The pushed word addresses the instruction following CALL. -/
  link : readLE t.mem (sp - 8) 8 = bias + coreAMD64EvalScriptBase + 9555
  /-- The saved link is a user address. -/
  user : (bias + coreAMD64EvalScriptBase + 9555).toNat < 2 ^ 47
  /-- RDI addresses the local SHA object. -/
  arg : t.regs 7 = sp + 1488#64
  /-- The caller saves the context in RBX. -/
  saved : t.regs 3 = sp + 1488#64
  /-- The copied key slot and frame registers survive. -/
  regs : t.regs 5 = sp + 1840 ∧ t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13
  /-- REP STOSQ consumed the original count. -/
  count : t.regs 1 = 0
  /-- The SysV direction flag is clear at the constructor. -/
  direction : t.directionFlag = false
  /-- The stores include only the SHA context and the link. -/
  state : t.mem = storeLE 8 (zeroed s.mem sp) (sp - 8)
    (bias + coreAMD64EvalScriptBase + 9555)

/-- At the linked SHA constructor the pushed return address is
EvalScript+9555 and the context pointer is available twice. -/
theorem Ready.constructor
    (ready : Ready p (bias + coreAMD64EvalScriptBase) sp buf u s)
    (image : Mapped (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript s.mem)
    (exec : UserSpan p.executable (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size)
    (target : Mapped (bias + coreAMD64Sha256CtorBase) coreAMD64Sha256Ctor s.mem)
    (run : UserSpan p.executable (bias + coreAMD64Sha256CtorBase) coreAMD64Sha256Ctor.size)
    (rsp : s.regs 4 = sp) (clear : s.directionFlag = false)
    (ctx : UserSpan p.writable (s.regs 7) 104)
    (aligned : (sp - 8).toNat % 16 = 8)
    (read : UserSpan p.readable (sp - 8) 8) (write : UserSpan p.writable (sp - 8) 8) :
    ∃ t, Constructor p bias sp s t := by
  let base := bias + coreAMD64EvalScriptBase + 9537#64
  have mapped := region_mapped image 9537 18
  have ex := region_span exec (by decide +kernel : 9537 + 18 ≤ coreAMD64EvalScript.size)
  rw [← callCode_eq] at mapped ex
  have loc : base + 130655 = bias + coreAMD64Sha256CtorBase := by
    simp only [base, BitVec.add_assoc]
    rfl
  have valid : (base + 130655).toNat < 2 ^ 47 := by
    rw [loc, ← BitVec.add_zero (bias + coreAMD64Sha256CtorBase)]
    exact (run.2 0 (by decide +kernel)).1
  have start : (⟨base + 0, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s := by
    rw [addZero, ← show s.pc = base from ready.pc]
  rw [ready.dst] at ctx
  have call := invoke (f := s.flags) (fs := s.fsBase) mapped ex rsp ready.frame
    ready.dst ready.count ready.value clear ctx write valid
  rw [start] at call
  obtain ⟨_, t, path, pc, tls, top, bp, arg, saved, count, flag, src, slot, out⟩ := call
  have back : base + 18 = bias + coreAMD64EvalScriptBase + 9555 := by
    rw [show base = bias + coreAMD64EvalScriptBase + 9537#64 from rfl,
      BitVec.add_assoc _ 9537#64 18]
    rfl
  rw [back] at out
  have atCtor := pc.trans loc
  exact ⟨t, path, atCtor, by rw [atCtor]; exact preserve path target run,
    by rw [atCtor]; exact run, tls, top, aligned, read, by rw [out]; exact Scan.read_eight ..,
    (exec.2 9555 (by decide +kernel)).1, arg, saved, ⟨bp, src, slot⟩, count, flag, out⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
