import BtcLean.Impl.ISA.X86.EvalHashRequest

/-!
  # The reached x86-64 allocation for a P2PKH digest

  OP_HASH160 uses R13 to retain the last occupied slot on
  the four-slot stack. The nested allocator sees the actual
  pushed return address and its mapped entry text.

  Checked claims:
  * The linked handler reaches operator new with the checked
    stack alignment, 20-byte argument and return link at +2675.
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

variable {canary low err ret data stop : Word} {live : Word → Prop} {heap : Memory}

/-- The linked call writes only the digest header and return link.
The next stack read can still use the address of the copied key. -/
structure Requested (p : Permissions) (bias sp fs old : Word) (s t : State) : Prop where
  /-- The handler reaches operator new via checked steps. -/
  path : CheckedTrace p s t
  /-- The CALL targets the pinned allocator. -/
  pc : t.pc = bias + coreAMD64OperatorNewBase
  /-- The allocator entry is present. -/
  text : Mapped t.pc coreAMD64OperatorNew t.mem
  /-- The allocator entry is executable. -/
  exec : UserSpan p.executable t.pc coreAMD64OperatorNew.size
  /-- The segment register is unchanged. -/
  tls : t.fsBase = fs
  /-- The link occupies the top stack word. -/
  top : t.regs 4 = sp - 8
  /-- The call meets the SysV alignment requirement. -/
  aligned : (sp - 8).toNat % 16 = 8
  /-- The return word is readable. -/
  read : UserSpan p.readable (sp - 8) 8
  /-- The return word points after this CALL. -/
  link : readLE t.mem (sp - 8) 8 = bias + coreAMD64EvalScriptBase + 2675
  /-- The continuation is a user address. -/
  user : (bias + coreAMD64EvalScriptBase + 2675).toNat < 2 ^ 47
  /-- RDI carries the digest length. -/
  size : t.regs 7 = 20
  /-- The saved registers retain the stack top, frame, length and script. -/
  saved : t.regs 5 = sp + 1840 ∧ t.regs 3 = 20 ∧
    t.regs 13 = old + 48 ∧ t.regs 14 = 20 ∧ t.regs 12 = s.regs 12
  /-- The temporary clear precedes the pushed link. -/
  state : t.mem = storeLE 8 (cleared s.mem sp) (sp - 8)
    (bias + coreAMD64EvalScriptBase + 2675)

/-- The reached hash handler enters operator new with the ABI
argument and the actual address of the copied key's slot. -/
theorem Entered.call
    (entry : Entered p (bias + coreAMD64EvalScriptBase) sp fs err ret data stop r m s)
    (copy : Copy.Resources p live heap (bias + coreAMD64EvalScriptBase + 1094)
      sp low (r 7) fs canary)
    (aligned : sp.toNat % 16 = 0)
    (head : Output.Header s.mem (r 7) old (old + 72) (old + 96))
    (image : Mapped (bias + coreAMD64OperatorNewBase) coreAMD64OperatorNew s.mem) :
    ∃ call, Requested p bias sp fs old s call := by
  let base := bias + coreAMD64EvalScriptBase
  obtain ⟨addr, tls, regs, frame, _, _, _, arg, _, _, _, _, opcode, _⟩ := entry
  have hot := region_mapped frame.image 2564 111
  have arm := region_mapped frame.image 8134 16
  have ex := region_span frame.exec (by decide +kernel : 2564 + 111 ≤ coreAMD64EvalScript.size)
  have coldEx := region_span frame.exec (by decide +kernel : 8134 + 16 ≤ coreAMD64EvalScript.size)
  have branch : base + 8134#64 = base + 2564#64 + 5570 := by
    rw [BitVec.add_assoc base 2564#64 5570]; rfl
  rw [← code_eq.1] at hot ex
  rw [← code_eq.2, branch] at arm coldEx
  have loc : base + 2564#64 + 2971324 = bias + coreAMD64OperatorNewBase := by
    simp only [base, BitVec.add_assoc]
    rfl
  have executable : UserSpan p.executable (bias + coreAMD64OperatorNewBase)
      coreAMD64OperatorNew.size := by
    have h := copy.entry
    rw [Copy.copyLocation] at h
    rw [BitVec.add_assoc] at h
    exact h
  have valid : (base + 2564#64 + 2971324).toNat < 2 ^ 47 := by
    rw [loc]
    rw [← BitVec.add_zero (bias + coreAMD64OperatorNewBase)]
    exact (executable.2 0 (by decide +kernel)).1
  have write : UserSpan p.writable (sp - 8) 8 := by
    rw [Payload.linkAt copy.depth]
    exact copy.write.field 112 8 (by decide)
  have start : (⟨base + 2564#64 + 0, s.regs, s.flags, s.mem, fs⟩ : State) = s := by
    rw [addZero, show base + 2564#64 = s.pc from addr.symm, ← tls]
  have result := request (f := s.flags) (fs := fs) hot arm regs.1 regs.2.1 opcode
    aligned frame.access frame.write write arg copy.output.2.1 head valid ex coldEx
  rw [start] at result
  obtain ⟨_, call, path, pc, thread, rsp, bp, size, input, slot, len, scriptAt, out⟩ := result
  have back : base + 2564#64 + 111 = base + 2675 := by
    rw [BitVec.add_assoc base 2564#64 111]; rfl
  rw [back] at out
  have atNew := pc.trans loc
  refine ⟨call, path, atNew, by rw [atNew]; exact preserve path image executable,
    by rw [atNew]; exact executable, thread, rsp, ?_, ?_, ?_,
    (frame.exec.2 2675 (by decide +kernel)).1, input, ⟨bp, size, slot, len, scriptAt⟩, out⟩
  · rw [Payload.linkAt copy.depth, BitVec.toNat_add]
    have align := copy.aligned
    change ((low + 16).toNat + 112) % 2 ^ 64 % 16 = 8
    omega
  · rw [Payload.linkAt copy.depth]
    exact copy.read.field 112 8 (by decide)
  rw [out]
  exact Scan.read_eight ..

end BtcLean.Impl.ISA.X86.Eval.Hash
