import BtcLean.Impl.ISA.X86.EvalLegacyModeSetup

/-!
  # Calling Core's x86-64 SHA-256 constructor for any regular method

  The ordinary path saves the isolated ANYONECANPAY flag, puts
  the writer address in RDI and pushes the linked return address.

  Checked claims:
  * The callee sees the original script, input index and transaction pointer.
  * The return slot is immediately below the ordinary frame.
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

/-- The saved flag and the link are the two stores before entry. -/
def modeCallFrame (m : Memory) (base sp : Word) (method : UInt8) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 64) (payMask method)) (sp - 8) (base + 230)

/-- The ordinary path calls the SHA-256 constructor on the local
receiver with the original transaction pointer retained in R15. -/
theorem modeCall {method : UInt8} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (saved : r 13 = sp + 624) (flag : r 5 = payMask method)
    (write : UserSpan p.writable (sp + 64) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98176).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 218, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98176 ∧ t.fsBase = fs ∧
      t.mem = modeCallFrame m base sp method ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = sp + 624 ∧ t.regs 7 = sp + 624 ∧ t.regs 5 = payMask method) := by
  x86_block code
  simp only [top, zeroAdd, flag]
  refine ⟨write, ?_⟩
  have stored := Eval.mapStore (v := payMask method) code ex write
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, saved, saved, flag⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
