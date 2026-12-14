import BtcLean.Impl.ISA.X86.EvalPayloadSpareAlloc

/-!
  # The checked x86-64 in-place transfer

  The executable inline bytes and the loader slot come from the initial
  state. A single allocation response and the checked header stores
  retain them until the copy branch.

  Checked claims:
  * Both copies reach the same block with the requested bytes.
  * The copy preserves live executable images.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open Numeric (handler)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory} {r : Nat → Word}
  {base bias fn sp fs buf ptr elt a : Word} {bytes : List UInt8} {n : Nat} {s t u : State}
  {response : State → Option State}

variable {script : Word}

/-- The two copy paths agree at offset 1887. Only a bulk move uses memmove. -/
theorem spareMove (mapped : Mapped (spareBase bias) handler m)
    (ex : UserSpan p.executable (spareBase bias) handler.size)
    (code : Span live (spareBase bias) handler.size)
    (inlineText : Mapped (spareBase bias + 7077) spareByte m)
    (inlineExec : UserSpan p.executable (spareBase bias + 7077) spareByte.size)
    (held : SpareSaved r sp elt script n) (top : r 4 = sp)
    (reg : r 1 = ptr) (src : r 6 = buf)
    (write : UserSpan p.writable (sp - 8) 8) (read : UserSpan p.readable (sp - 8) 8)
    (slot : Span live (sp - 8) 8) (align : (sp - 8).toNat % 16 = 8)
    (bytes : Span live buf n) (source : UserSpan p.readable buf n)
    (gap : DisjointRead (sp - 8) 8 buf n)
    (alloc : DataAllocation live p ptr n) (pos : 0 < n) (bound : n ≤ 520)
    (loader : 1 < n → Memmove.Resolved p bias fn m ∧
      DisjointRead (sp - 8) 8 (bias + coreAMD64MemmoveSlot) 8 ∧
      Memmove.Runtime p live fn response) :
    let base := spareBase bias
    ∃ t, SpareViaCopy p live response base fn sp buf ptr n
          ⟨if n = 1 then base + 7077 else base + 779, r, .compare true (word n) 1, m, fs⟩ t ∧
      SpareCopied live base sp fs elt script ptr buf n m t := by
  by_cases one : n = 1
  · subst n
    obtain ⟨_, t, path, pc, seg, keep, cur, dst, copy⟩ :=
      spareInline (fs := fs) inlineText held top reg src source alloc.2.1 (alloc.apart bytes)
        (ex.2 793 (by decide +kernel)).1 inlineExec
    have same : Heap.Preserved live (sp - 8) 8 m m := fun _ _ _ _ => rfl
    exact ⟨t, path, pc, seg, keep, cur, dst, same.copy alloc copy, copy.2⟩
  · have bulk : 1 < n := by omega
    obtain ⟨loaded, safe, runtime⟩ := loader bulk
    simp only [one, ↓reduceIte]
    exact spareBulk rfl mapped ex code held top reg src write read slot align bytes source
      gap alloc bulk bound loaded safe runtime

/-- A successful push takes a single allocation followed by the actual
copy path at the saved return link and destination. -/
def SpareCalls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp buf ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ mid, Numeric.ViaNew p live response (bias + coreAMD64OperatorNewBase)
      (spareBase bias + 730) (sp - 8) (word n) ptr s mid ∧
    SpareViaCopy p live response (spareBase bias) fn sp buf ptr n mid t

/-- The only further effects after the transfer are checked instructions. -/
theorem SpareCalls.append (via : SpareCalls p live response bias fn sp buf ptr n s t)
    (run : CheckedTrace p t u) : SpareCalls p live response bias fn sp buf ptr n s u :=
  via.elim fun mid paths => ⟨mid, paths.1, paths.2.append run⟩

/-- The two runtime responses retain every protected executable image. -/
theorem SpareCalls.mapped {code : Array (BitVec 8)}
    (via : SpareCalls p live response bias fn sp buf ptr n s t)
    (image : Mapped a code s.mem) (ex : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem :=
  via.elim fun _ paths => paths.2.mapped (paths.1.mapped image ex span) ex span

/-- The supplied reader vector and the newly allocated payload agree
byte for byte before either end pointer is advanced. -/
def SpareFilled (live : Word → Prop) (base sp fs elt script ptr : Word)
    (m : Memory) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = base + 793 ∧ t.fsBase = fs ∧ SpareSaved t.regs sp elt script bytes.length ∧
  t.regs 4 = sp ∧ t.regs 1 = ptr ∧ SpareKept live sp elt m t.mem ∧
  Output.Header t.mem elt ptr ptr (ptr + word bytes.length) ∧
  ∀ i, ∀ hi : i < bytes.length, t.mem (ptr + word i) = bytes[i].toBitVec

end BtcLean.Impl.ISA.X86.Eval.Payload
