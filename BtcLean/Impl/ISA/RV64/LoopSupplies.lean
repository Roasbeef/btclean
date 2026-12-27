import BtcLean.Impl.ISA.RV64.LoopNeeds

/-!
  # What the runtime supplies for btcd's Execute on RV64

  A run of Execute starts in some memory. Its inputs are the bytes that no function
  of the loop writes, and they keep the values of the start.

  Checked claims:
  * If the runtime meets its contracts and the memory at the start holds the inputs
    of the loop, then the loop has all that it needs. The bounds for the heap depend
    only on the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Tokenizer (Permitted rvData)
open BtcLean.Script (SpendContext)
open BtcLean.Serialize

/-- A run of Execute under the legacy rules. The premises of the run are the inputs
`K` with their values in the memory `m` at the start. A tapscript reserves `grow` and `sign` for
its open conditionals and its signature checks. -/
noncomputable def startJob (p : Permissions) (H : GoHeap) (flags : Script.Flags)
    (spend : SpendContext) (pl : Place) (scripts : Scripts) (K : Word → Prop) (m : Memory)
    (fee need : Nat) (grow sign : Nat := 0) : Job where
  p := p
  H := H
  ctx := ⟨flags, .base, spend.signatureChecker none none, (scripts 0).1⟩
  pl := pl
  extra I heap := ∀ x, K x → I x ∧ heap x = m x
  steady _ _ _ _ h same x mem :=
    have old := h x mem
    ⟨(same x old.1).1, (same x old.1).2.trans old.2⟩
  fee := fee
  need := need
  grow := grow
  sign := sign

/-- The library `lib` and the heap serve Execute for the transaction `body`. The
hash and signature calls are `S`, `V` and `E`. The runtime calls of the loop use
`depth` bytes of the stack and take `cost` bytes from the heap, and a call of the
signature hash uses `e` bytes and takes `sum`. An opcode takes `inner` bytes, or
`fee` bytes with its VERIFY form, and it uses `need` bytes of the stack. -/
structure Supplies (p : Permissions) (lib : Library) (H : GoHeap) (S V E : Service)
    (body : TxBody) (depth cost inner e sum fee need : Nat) : Prop where
  /-- The runtime calls of the loop. -/
  calls : LoopLibrary p lib H depth cost
  /-- The calls of the signature opcodes. -/
  signatures : OpCheckSig.Calls p lib H S V E e sum
  /-- The double hash runs from machine code. -/
  covers : Digest.Covers p H S e sum
  /-- The hash call covers the frames of its first steps. -/
  hash : 296 ≤ S.depth
  /-- The constant data can be read. -/
  data : Permitted p.readable rvData
  /-- The heap budget for one opcode. -/
  fees : LoopFees H 10000 0 cost inner fee
  /-- The stack for Step and its callees. -/
  deep : 1240 ≤ need ∧ 480 + depth ≤ need ∧ 1704 + S.depth + V.depth ≤ need ∧
    1280 + E.depth ≤ need ∧ 1400 + e ≤ need
  /-- The heap for OP_CHECKSIG. -/
  single : ∀ m a (c : OpCheckSig.Call) code sig, Spend.TxRead.body m (c.vm + 8) = body →
    code.length ≤ 10000 → sig.length ≤ 520 →
      OpCheckSig.checkCost H S V E a c code sig m + H.charge 1 ≤ inner
  /-- The heap for the operands of OP_CHECKMULTISIG. -/
  operands : ∀ n k, k ≤ n → n ≤ 20 → Multisig.operandCost H n k ≤ inner
  /-- The heap for OP_CHECKMULTISIG. -/
  several : ∀ m (c : Multisig.Call) code, Spend.TxRead.body m (c.vm + 8) = body →
    code.length ≤ 10000 → c.keys.length ≤ 20 → c.sigs.length ≤ c.keys.length →
      (∀ x ∈ c.sigs, x.bytes.length ≤ 520) → Multisig.multisigCost H S V sum c code m ≤ inner

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {spend : SpendContext}
  {depth cost inner e sum fee need index grow sign : Nat} {pl : Place} {scripts : Scripts}
  {mark : Word}
  {K : Word → Prop} {m : Memory} {flags : Script.Flags}

/-- The loop has all that it needs. -/
theorem Supplies.needs (h : Supplies p lib H S V E spend.tx.body depth cost inner e sum fee need)
    (given : LoopGiven p S V E spend index pl scripts mark K m)
    (engine : Span p.readable pl.vm 440 ∧ Span p.writable pl.vm 440) (tap : pl.tap = 0)
    (list : pl.count < 2 ^ 61 ∧ pl.table.toNat % 8 = 0)
    (sizes : ∀ i < pl.count, (scripts i).1.length ≤ 10000 ∧ Spend.Parses (scripts i).1) :
    LoopNeeds (startJob p H flags spend pl scripts K m fee need grow sign) lib S V E spend index
    scripts
      mark depth cost inner e sum := by
  have extra (I : Word → Prop) (heap : Memory)
      (same : ∀ x, K x → I x ∧ heap x = m x) :
      LoopGiven p S V E spend index pl scripts mark I heap := given.steady same
  obtain ⟨d1, d2, d3, d4, d5⟩ := h.deep
  have small : ((startJob p H flags spend pl scripts K m fee need grow sign).core.plain
    inner).need =
      need - 176 - 48 := by simp only [Job.plain, Job.core, startJob]
  exact {
    given := extra
    calls := h.calls
    signatures := {
      checker := rfl
      known := fun I heap same => (extra I heap same).checks
      deep := by rw [small]; omega
      hash := h.hash
      calls := h.signatures
      covers := h.covers
      single := fun I heap a c code sig same vm long short =>
        h.single heap a c code sig (by rw [vm]; exact (extra I heap same).checks.body.symm)
          long short
      operands := h.operands
      several := fun I heap c code same vm long few less short =>
        h.several heap c code (by rw [vm]; exact (extra I heap same).checks.body.symm)
          long few less short }
    engine := engine
    data := h.data
    rules := ⟨rfl, tap⟩
    fees := h.fees
    deep := ⟨d1, d2⟩
    list := list
    sizes := sizes }

end BtcLean.Impl.ISA.RV64.Loop
