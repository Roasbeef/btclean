import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.X86.CheckSigVisit
import BtcLean.Impl.ISA.X86.LoopFees
import BtcLean.Impl.ISA.X86.MultisigRun
import BtcLean.Impl.ISA.X86.MultisigVisit

/-!
  # The stack and the heap for one opcode on x86-64

  Every opcode proof asks for some stack below the frame and for some room on
  the heap. This structure collects the bounds for one script.

  Checked claims:
  * The bounds survive a larger fee and a deeper stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Call Item operandCost)
open BtcLean.Impl.ISA.X86.CheckSigLoop (entryArgs)

/-- One opcode of the script needs at most this much. -/
structure Prices (j : Job) (f : Fees) : Prop where
  /-- The stack for the opcodes and all their callees. -/
  deep : 2200 + f.stack ≤ j.need
  /-- The longer array of open conditionals. The reserve for each new word pays a part of it. -/
  words : PaysGrowth j.H j.ctx.script.length j.growth j.fee
  /-- Script errors, a message, a flag and a number. -/
  small : ∀ n ≤ 128, 4 * j.H.charge 24 + j.H.charge 1 + j.H.charge n ≤ j.fee
  /-- The digest of a hash opcode and what its hash function takes. -/
  digest : j.H.charge 32 + j.H.charge 20 + f.hash ≤ j.fee
  /-- OP_CHECKSIG under the legacy rules. -/
  checkSig : j.ctx.sigVersion = .base → ∀ (v : Visit) m (key sig : Item), j.extra v.I m →
    sig.bytes.length ≤ 520 →
    OpCheckSig.opcodeCost j.H f.parse f.sha f.check f.ask (entryArgs j key sig) (cursor j v)
      j.ctx.script sig.bytes m ≤ j.fee
  /-- OP_CHECKSIG in the script of a version-zero witness program. -/
  witness : j.ctx.sigVersion = .witnessV0 →
    OpCheckSig.segwitCost j.H f.parse f.wire f.check f.ask ≤ j.fee
  /-- The numbers and the tables of OP_CHECKMULTISIG. A tapscript cannot use this opcode. -/
  operands : j.ctx.sigVersion ≠ .tapscript → ∀ n m, m ≤ n → n ≤ 20 → operandCost j.H n m ≤ j.fee
  /-- OP_CHECKMULTISIG. -/
  checkMultiSig : j.ctx.sigVersion ≠ .tapscript → ∀ I m (c : Call) k, j.extra I m →
    c.vm = j.pl.vm → c.keys.length ≤ 20 → c.sigs.length ≤ c.keys.length →
    (∀ x ∈ c.sigs, x.bytes.length ≤ 520) →
    Multisig.multisigCost j.H f.parse (DoubleHash.cost j.H f.sha) f.check f.wire c
      (j.ctx.script.drop k) m ≤ j.fee
  /-- With enough heap for one opcode the cache of the type assertion is
  valid. -/
  cached : ∀ m, j.fee ≤ j.H.room m → writerAssert.Cached j.p j.H m

variable {j : Job} {f : Fees} {F k : Nat}

/-- More heap and more stack do no harm. -/
theorem Prices.raise (h : Prices j f) (more : j.fee ≤ F) : Prices ((j.pay F).under k) f where
  deep := h.deep.trans (Nat.le_add_right _ _)
  words n k few wide more_ small :=
    (h.words n k few wide more_ small).trans (Nat.add_le_add_right more _)
  small n le := (h.small n le).trans more
  digest := h.digest.trans more
  checkSig base v m key sig extra short := (h.checkSig base v m key sig extra short).trans more
  witness kind := (h.witness kind).trans more
  operands plain n m le few := (h.operands plain n m le few).trans more
  checkMultiSig plain I m c k extra vm keys sigs short :=
    (h.checkMultiSig plain I m c k extra vm keys sigs short).trans more
  cached m room := h.cached m (more.trans room)

end BtcLean.Impl.ISA.X86.Loop
