import BtcLean.Impl.ISA.X86.EvalLegacyDecision

/-!
  # The first ordinary x86-64 SignatureHash write

  The loaded version is copied through EAX to a four-byte
  temporary. The called Write service receives that temporary
  in RSI and its exact byte length in RDX.

  Checked claims:
  * The version comes from byte offset 48 of the saved transaction.
  * Only the four-byte temporary and the return slot are written.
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

/-- The version copy and the actual return address in instruction order. -/
def versionFrame (m : Memory) (base sp tx : Word) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 140) (resize false (readLE m (tx + 48) 4)))
    (sp - 8) (base + 262)

/-- The ordinary path reaches Write with four bytes at the local
copy of the transaction version and the initialized receiver in RDI. -/
theorem versionCall {tx : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (saved : r 13 = sp + 624) (body : r 15 = tx)
    (read : UserSpan p.readable (tx + 48) 4)
    (write : UserSpan p.writable (sp + 140) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 230, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = versionFrame m base sp tx ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = tx ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = sp + 624 ∧ t.regs 7 = sp + 624 ∧ t.regs 5 = r 5 ∧
      t.regs 6 = sp + 140 ∧ t.regs 2 = 4) := by
  x86_block code
  simp only [body, top, zeroAdd]
  refine ⟨read, write, ?_⟩
  have stored := Eval.mapStore (v := resize false (readLE m (tx + 48) 4)) code ex write
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, body, rfl, rfl, saved, saved, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
