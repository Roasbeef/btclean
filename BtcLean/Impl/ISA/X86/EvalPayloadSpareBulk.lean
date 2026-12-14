import BtcLean.Impl.ISA.X86.EvalPayloadSpareTransfer

/-!
  # The in-place x86-64 push calls the resolved memmove

  The bulk path checks the caller's actual arguments and follows the
  pinned import stub. The SysV response preserves the saved registers,
  live bytes and header while filling the new allocation.

  Checked claims:
  * The call reaches the resolved import and returns at the real link.
  * Every destination byte equals its reader byte before the call.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open StackCopy (DataAllocation)
open VectorFrame (addZero)
open Numeric (handler)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m out : Memory} {f : Flags} {r : Nat → Word}
  {base bias fn sp fs buf ptr elt stack a : Word} {bytes : List UInt8} {n : Nat} {s t : State}
  {response : State → Option State}

variable {script : Word}

/-- A single-byte move has no library edge. For a longer push the checked
call and resolved jump enter memmove and the reload follows its response. -/
def SpareViaCopy (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf ptr : Word) (n : Nat) (s t : State) : Prop :=
  if n = 1 then CheckedTrace p s t else
    ∃ back, Memmove.Via p live response fn (base + 790) (sp - 8) buf ptr n s back ∧
      CheckedTrace p back t

/-- At the publication block, the registers name the destination and
the new bytes equal the original source throughout the requested range. -/
def SpareCopied (live : Word → Prop) (base sp fs elt script ptr buf : Word) (n : Nat)
    (m : Memory) (t : State) : Prop :=
  t.pc = base + 793 ∧ t.fsBase = fs ∧ SpareSaved t.regs sp elt script n ∧
    t.regs 4 = sp ∧ t.regs 1 = ptr ∧ Heap.Preserved live (sp - 8) 8 m t.mem ∧
    ∀ i, i < n → t.mem (ptr + word i) = m (buf + word i)

private theorem copyTarget (whereAt : base = bias + coreAMD64EvalScriptBase + 1094) :
    base + -8189958 = bias + coreAMD64MemmovePLTBase := by
  rw [whereAt, BitVec.add_assoc, BitVec.add_assoc]
  rfl

/-- The bulk path reaches memmove through its pinned jump slot, then
reloads the destination returned by the finite copy response. -/
theorem spareBulk (whereAt : base = bias + coreAMD64EvalScriptBase + 1094)
    (mapped : Mapped base handler m) (ex : UserSpan p.executable base handler.size)
    (code : Span live base handler.size)
    (held : SpareSaved r sp elt script n) (top : r 4 = sp)
    (reg : r 1 = ptr) (src : r 6 = buf)
    (write : UserSpan p.writable (sp - 8) 8) (read : UserSpan p.readable (sp - 8) 8)
    (slot : Span live (sp - 8) 8) (align : (sp - 8).toNat % 16 = 8)
    (bytes : Span live buf n) (source : UserSpan p.readable buf n)
    (gap : DisjointRead (sp - 8) 8 buf n)
    (alloc : DataAllocation live p ptr n) (bulk : 1 < n) (bound : n ≤ 520)
    (loaded : Memmove.Resolved p bias fn m)
    (safe : DisjointRead (sp - 8) 8 (bias + coreAMD64MemmoveSlot) 8)
    (runtime : Memmove.Runtime p live fn response) :
    ∃ t, SpareViaCopy p live response base fn sp buf ptr n ⟨base + 779, r, f, m, fs⟩ t ∧
      SpareCopied live base sp fs elt script ptr buf n m t := by
  have low : (base + -8189958).toNat < 2 ^ 47 := by
    rw [copyTarget whereAt]
    have first := (loaded.2.1.2 0 (by decide +kernel)).1
    rwa [show BitVec.ofNat 64 0 = 0 from rfl, addZero] at first
  obtain ⟨_, ⟨pc, rs, flags, mem, thread⟩, path, dest, seg, rsp, dst, arg, len, saved, state⟩ :=
    spareCall (f := f) (fs := fs) mapped held top reg src write low ex
  dsimp only at dest seg rsp dst arg len saved state
  rw [copyTarget whereAt] at dest
  subst pc thread mem
  have link : readLE (storeLE 8 m (sp - 8) (base + 790)) (sp - 8) 8 = base + 790 :=
    Scan.read_eight ..
  have valid : (base + 790).toNat < 2 ^ 47 := (ex.2 790 (by decide +kernel)).1
  have loader : Memmove.Resolved p bias fn (storeLE 8 m (sp - 8) (base + 790)) :=
    ⟨Eval.mapStore loaded.1 loaded.2.1 write, loaded.2.1, loaded.2.2.1,
      (safe.read_store _ _).trans loaded.2.2.2.1, loaded.2.2.2.2⟩
  obtain ⟨⟨back, rt, ff, out, tls⟩, via, moved⟩ :=
    Memmove.invoke (r := rs) (f := flags) (fs := fs) loader runtime (by rw [rsp]; exact align)
      (by rw [rsp]; exact read) (by rw [rsp]; exact slot) (by rw [rsp, link]; exact valid) len
      bulk bound (by rw [arg]; exact source) (by rw [arg]; exact bytes)
      (by rw [dst]; exact alloc.2.1) (by rw [dst]; exact alloc.1.2.2)
  obtain ⟨⟨ret, stack, segment, keepRegs, keep⟩, value, copied⟩ := moved
  dsimp only at ret stack segment keepRegs keep value copied
  rw [rsp, link] at ret
  rw [rsp, BitVec.sub_add_cancel] at stack
  rw [dst] at value
  subst back tls
  have after : SpareSaved rt sp elt script n := by
    simp (disch := decide) only [SpareSaved, keepRegs]
    exact saved
  have image := keep.mapped code (Eval.preserve path mapped ex)
  obtain ⟨_, t, run, pc, seg, done, backSP, current, same⟩ :=
    spareResume (f := ff) (fs := fs) image after stack value ex
  have spill : Framed m (storeLE 8 m (sp - 8) (base + 790)) (sp - 8) 8 :=
    fun _ _ sep => sep.read_store ..
  refine ⟨t, ?_, pc, seg, done, backSP, current, ?_, ?_⟩
  · rw [SpareViaCopy, ite_eq_right (by omega)]
    rw [rsp, link, arg, dst] at via
    exact ⟨_, via.prepend path, run⟩
  · rw [same]
    exact (Heap.of_framed spill).respond keep
  · intro i hi
    rw [same]
    rw [arg, dst] at copied
    exact (copied i hi).trans (spill.byte gap hi)

end BtcLean.Impl.ISA.X86.Eval.Payload
