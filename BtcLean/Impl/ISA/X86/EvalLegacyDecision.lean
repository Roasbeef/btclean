import BtcLean.Impl.ISA.X86.EvalLegacySelect
import BtcLean.Impl.ISA.X86.EvalLegacyOutputs

/-!
  # The linked legacy hash decision on x86-64

  The input has already passed its bounds check. The SINGLE branch
  reads the output count from the same transaction after the saves.
  Every other hash type proceeds directly to the writer setup.

  Checked claims:
  * The checked path reaches +2143 exactly for missing-output SINGLE.
  * Both destinations have the same frame and argument registers.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {i : Nat} {method : UInt8} {offset : Word}

/-- The destination for a base signature with the given method,
selected index and number of transaction outputs. -/
def destination (method : UInt8) (i count : Nat) : Word :=
  if Script.Sighash.isSingle method.toUInt32 ∧ count ≤ i then 2143 else 171

/-- The complete checked prefix preserves all bytes outside the frame. -/
theorem AtChoice.frame (h : AtChoice p base sp s i method t offset) :
    Scan.Framed s.mem t.mem sp 792 :=
  h.stores.symm ▸ maskedFrame_frame _ _ _

/-- Only SINGLE with no output at the selected index reaches the
special result. The ordinary path starts at the writer setup. -/
theorem AtChoice.branch
    (h : AtChoice p base sp s i method t
      (if Script.Sighash.isSingle method.toUInt32 then 136 else 171))
    (code : Mapped base coreAMD64SignatureHash s.mem)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (fits : i < 2 ^ 32)
    (header : UserSpan p.readable (s.regs 2) 40)
    (disjoint : DisjointRead sp 792 (s.regs 2) 40)
    (gap : (readLE s.mem (s.regs 2 + 32) 8).toNat =
      (readLE s.mem (s.regs 2 + 24) 8).toNat + 40 * n)
    (small : n ≤ 2 ^ 17) :
    ∃ u, AtChoice p base sp s i method u (destination method i n) := by
  by_cases single : Script.Sighash.isSingle method.toUInt32
  · obtain ⟨_, u, path, pc, tls, mem, stack, tx, j, script, amount, _⟩ :=
      outputs (f := t.flags) (fs := t.fsBase) (Eval.preserve h.path code ex) ex
        h.args.1 h.args.2 fits header
        (by
          erw [h.frame _ _ (disjoint.field 32 8 (by decide)),
            h.frame _ _ (disjoint.field 24 8 (by decide))]
          exact gap) small
    have start : t.pc = base + 136 := by rw [h.pc, ite_eq_left single]
    rw [← start] at path
    exact ⟨u, h.path.trans path, by simpa [destination, single] using pc,
      tls.trans h.tls, mem.trans h.stores, stack.trans h.top, ⟨tx, j⟩,
      ⟨script.trans h.refs.1, amount.trans h.refs.2⟩⟩
  exact ⟨t, by simpa [destination, single] using h⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
