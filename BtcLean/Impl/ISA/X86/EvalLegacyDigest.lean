import BtcLean.Impl.ISA.X86.EvalLegacyFinalize
import BtcLean.Impl.ISA.X86.EvalHashReset

/-!
  # The second SHA pass in x86-64 SignatureHash

    SignatureHash keeps the original result pointer in RBX across
  Reset, the 32-byte Write and the final Finalize. The latter two
  calls take the receiver from the previous method's RAX.

  Checked claims:
  * Reset receives the saved writer and returns to +1080.
  * The two calls use the same digest buffer and resume at +1096 and +1107.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The first Finalize return invokes Reset on the saved context and
pushes the actual return to +1080. -/
theorem resetCall (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98864).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 1072, r, f, m, fs⟩
      (DigestCall m sp fs r (base + 98864) (base + 1080) (r 13) (r 3)) := by
  x86_block code
  simp only [top]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The second Write submits the full 32-byte digest in RBX using
the receiver returned by Reset. -/
theorem digestCall (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 1080, r, f, m, fs⟩ (fun t =>
      DigestCall m sp fs r (base + 98272) (base + 1096) (r 0) (r 3) t ∧
      t.regs 6 = r 3 ∧ t.regs 2 = 32) := by
  x86_block code
  simp only [top]
  exact ⟨link, user, _, .refl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The last Finalize uses the actual Write result and the original
digest pointer. The return link points at the guard test. -/
theorem finalizeSecond (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98672).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 1096, r, f, m, fs⟩ (fun t =>
      DigestCall m sp fs r (base + 98672) (base + 1107) (r 0) (r 3) t ∧
      t.regs 6 = r 3) := by
  x86_block code
  simp only [top]
  exact ⟨link, user, _, .refl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
