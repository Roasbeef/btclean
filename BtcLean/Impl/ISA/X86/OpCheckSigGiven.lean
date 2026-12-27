import BtcLean.Impl.ISA.X86.OpCheckSigFacts

/-!
  # The inputs of btcd's CHECKSIG opcode for a legacy script on x86-64

  Checked claims:
  * The steps of the opcode keep its inputs, and its callees may read them.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.X86.SigParse (Args)

/-- The facts that hold during the whole opcode when the engine runs a legacy
script with a signature cache that `C` allows. -/
structure Given (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (q : Args)
    (cur : Cursor) (flags : Script.Flags) (script sig key : List UInt8) (index : Nat)
    (C : Word → Prop := (· = 0)) : Prop
    extends Facts p H a m q cur flags script sig key index C where
  /-- There is no witness program. -/
  legacy : Source p H a m (q.vm + 392) 8 ∧ readLE m (q.vm + 392) 8 = 0

variable {p : Permissions} {H : GoHeap} {a : StackArea} {m start heap : Memory} {q : Args}
  {sp g : Word} {cur : Cursor} {flags : Script.Flags} {script sig key : List UInt8}
  {index depth cost : Nat} {I : Word → Prop} {L : Layout} {l : Segwit.Fields} {C : Word → Prop}

/-- The inputs of the opcode are inputs below its frame. -/
theorem Given.within {k d top : Nat} (h : Given p H a m q cur flags script sig key index C)
    (f : GoFrame p H a g I start m) (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Given p H (a.callee k d top) m q cur flags script sig key index C :=
  ⟨h.toFacts.within f deep fits, h.legacy.1.callee f.held deep fits, h.legacy.2⟩

/-- The steps of the opcode keep its inputs. -/
theorem Given.after (h : Given p H ⟨sp, depth, L.top⟩ m q cur flags script sig key index C)
    (k : Kept p H L sp g depth I start m l cost heap) :
    Given p H ⟨sp, depth, L.top⟩ heap q cur flags script sig key index C := by
  have same := k.load h.legacy.1 0 8 (by decide)
  rw [BitVec.add_zero] at same
  exact ⟨h.toFacts.after k, k.source h.legacy.1, same.trans h.legacy.2⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
