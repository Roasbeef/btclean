import BtcLean.Impl.ISA.X86.EvalPayloadDelete
import BtcLean.Impl.ISA.X86.EvalPayloadBuffer

/-!
  # The x86-64 release after a final push

  Only an actual checked call at the pinned delete entry may use
  an external SysV response. Its pushed link replaces the old copy link.

  Checked claims:
  * The call uses the expected pointer, size and stack alignment.
  * The response resumes at the canary check with the success bit intact.
  * The only live bytes allowed to change belong to the pushed word.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)

/-- The checked delete request includes both the loaded symbol and
the return address following the CALL. -/
def Request (p : Permissions) (base sp buf : Word) (n : Nat) (s t : State) : Prop :=
  CheckedTrace p s t ∧ t.pc = deletePC (base + 0xd3b0) ∧
    Mapped t.pc coreAMD64SizedDelete t.mem ∧ UserSpan p.executable t.pc coreAMD64SizedDelete.size ∧
    t.regs 4 = sp - 8 ∧ (sp - 8).toNat % 16 = 8 ∧ UserSpan p.readable (sp - 8) 8 ∧
    readLE t.mem (sp - 8) 8 = base + 1438 ∧ (base + 1438).toNat < 2 ^ 47 ∧
    t.regs 7 = buf ∧ buf ≠ 0 ∧ t.regs 6 = word n

/-- The runtime must answer the reached delete call and preserve the named live set. -/
def Releases (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf : Word) (n : Nat) (s : State) : Prop :=
  ∀ call, Request p base sp buf n s call →
    ∃ back, response call = some back ∧ GetOp.Resumes live call back

/-- This part of the run uses one response at the delete entry. -/
def ViaDelete (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf : Word) (n : Nat) (s t : State) : Prop :=
  ∃ call, Request p base sp buf n s call ∧ response call = some t ∧ GetOp.Resumes live call t

/-- The delete stack slot is the incoming link slot of the preceding helper. -/
theorem linkAt (top : sp = low + 136) : sp - 8 = low + 16 + word 112 := by
  rw [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- The checked destructor reaches its linked target, then the ABI
contract returns to the canary check. The caller retains all live
memory except the pushed return address. -/
theorem release (code : Mapped base coreAMD64EvalScript s.mem)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (del : Mapped (deletePC (base + 0xd3b0)) coreAMD64SizedDelete s.mem)
    (ex : UserSpan p.executable (deletePC (base + 0xd3b0)) coreAMD64SizedDelete.size)
    (access : UserSpan p.readable sp 1848)
    (top : sp = low + 136) (aligned : (low + 16).toNat % 16 = 8)
    (read : UserSpan p.readable (low + 16) 120) (write : UserSpan p.writable (low + 16) 120)
    (path : CheckedTrace p s t) (ready : CleanupAt base fs sp buf heap t)
    (nonnull : buf ≠ 0) (limit : readLE heap (sp + 304#64) 8 = buf + word n)
    (runtime : Releases p live response base sp buf n s) :
    ∃ back, ViaDelete p live response base sp buf n s back ∧
      back.pc = base + 1438 ∧ back.fsBase = fs ∧ back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧
      back.regs 14 = 1 ∧ Heap.Preserved live (sp - 8) 8 heap back.mem := by
  obtain ⟨pc, rs, flags, mem, tls⟩ := t
  obtain ⟨loc, stack, bp, key, cur, last, yes, vec, eq⟩ := ready
  dsimp only at loc stack bp key cur last yes vec eq
  subst pc tls mem
  have image := region_mapped (preserve path code exec) 0 2048
  have fetch := region_span exec (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at image fetch
  have readable : UserSpan p.readable (sp - 8) 8 := by
    rw [linkAt top]
    exact read.field 112 8 (by decide)
  have writable : UserSpan p.writable (sp - 8) 8 := by
    rw [linkAt top]
    exact write.field 112 8 (by decide)
  have slot : (sp - 8).toNat % 16 = 8 := by
    rw [linkAt top, BitVec.toNat_add]
    change ((low + 16).toNat + 112) % 2 ^ 64 % 16 = 8
    omega
  have target : (base + 0x2d4540).toNat < 2 ^ 47 := by
    rw [deleteAddress, ← BitVec.add_zero (deletePC _)]
    exact (ex.2 0 (by decide +kernel)).1
  obtain ⟨_, call, run, addr, seg, rsp, saved, answer, arg, size, store⟩ :=
    callDelete (f := flags) (fs := fs) image access writable stack bp cur last yes vec limit
      nonnull target fetch
  have link : readLE call.mem (sp - 8) 8 = base + 1438 := by rw [store, Scan.read_eight]
  have steps := path.trans run
  have ask : Request p base sp buf n s call :=
    ⟨steps, addr, by rw [addr]; exact preserve steps del ex, by rw [addr]; exact ex,
      rsp, slot, readable, link, (fetch.2 1438 (by decide +kernel)).1, arg, nonnull, size⟩
  obtain ⟨back, reply, resume⟩ := runtime call ask
  refine ⟨back, ⟨call, ask, reply, resume⟩, ?_, resume.2.2.1.trans seg, ?_,
    (resume.2.2.2.1 5 (by decide)).trans saved,
    (resume.2.2.2.1 14 (by decide)).trans answer, ?_⟩
  · rw [resume.1, rsp, link]
  · rw [resume.2.1, rsp, BitVec.sub_add_cancel]
  intro a j span gap
  rw [resume.2.2.2.2.read span, store, gap.read_store]

end BtcLean.Impl.ISA.X86.Eval.Payload
