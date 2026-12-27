import BtcLean.Impl.ISA.RV64.LegacyEnv
import BtcLean.Impl.ISA.Timelock
import BtcLean.Impl.ISA.X86.CheckGiven
import BtcLean.Impl.ISA.X86.LoopContracts
import BtcLean.Impl.ISA.X86.LoopImageSteady

/-!
  # The transaction in btcd's engine on x86-64

  The signature opcodes and the timelock opcodes read the transaction and the
  index of the signed input. No opcode changes them.

  Checked claims:
  * These facts depend only on the inputs, and more inputs do no harm.
  * They supply what the signature opcodes and the timelock opcodes need.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (TimeGiven)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend.TxRead (Aligned Sized Spans)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureChecker SpendContext)

/-- The engine at `vm` runs the spend `ctx` under the legacy rules, with the
signature cache `sc`, nil by default. The mark is 1 for a P2SH input. -/
structure SpendGiven (p : Permissions) (ctx : SpendContext) (vm : Word) (I : Word → Prop)
    (m : Memory) (mark : Word := 0) (sc : Word := 0) : Prop where
  /-- The transaction can be read, and it does not change. -/
  tx : Spans (Seen p I) m (vm + 8)
  /-- Its parts are aligned. -/
  lined : Aligned m (vm + 8)
  /-- Its scripts fit their capacities, and it is shorter than 1 GiB. -/
  sized : Sized m (vm + 8)
  /-- It is the transaction of the Script rule. -/
  body : ctx.tx.body = Spend.TxRead.body m (vm + 8)
  /-- The signed index, the version and the signature cache are inputs. -/
  own : Span (Seen p I) (vm + 72) 24
  /-- The signed index names an input. -/
  index : readLE m (vm + 72) 8 = word ctx.index ∧ ctx.index < Spend.TxRead.count m (vm + 16)
  /-- The version is zero. -/
  version : readLE m (vm + 80) 2 = 0
  /-- The engine knows whether this is a P2SH input. -/
  mark : readLE m (vm + 82) 1 = mark
  /-- The signature cache is `sc`. -/
  cache : readLE m (vm + 88) 8 = sc

variable {p : Permissions} {ctx : SpendContext} {vm : Word} {I J : Word → Prop}
  {m heap : Memory} {lib : Library} {H : GoHeap} {f : Fees} {checker : SignatureChecker}
  {mark sc : Word}

/-- The facts depend only on the inputs, and more inputs do no harm. -/
theorem SpendGiven.steady (h : SpendGiven p ctx vm I m mark sc)
    (same : ∀ x, I x → J x ∧ heap x = m x) : SpendGiven p ctx vm J heap mark sc := by
  have byte : ∀ x, Seen p I x → heap x = m x := fun x s => (same x s.2).2
  have field (off n : Nat) (fits : off + n ≤ 24) :
      readLE heap (vm + 72 + word off) n = readLE m (vm + 72 + word off) n :=
    read_steady (h.own.field off n fits) same
  have place (off : Nat) : vm + 72 + word off = vm + word (72 + off) := by
    rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have f0 := field 0 8 (by decide)
  have f1 := field 8 2 (by decide)
  have f2 := field 10 1 (by decide)
  have f3 := field 16 8 (by decide)
  rw [place] at f0 f1 f2 f3
  have count : Spend.TxRead.count heap (vm + 16) = Spend.TxRead.count m (vm + 16) := by
    have word' := Spend.TxRead.Spans.keep byte (h.tx.header.field 16 8 (by decide))
    have place' : vm + 8 + BitVec.ofNat 64 16 = vm + 16 + 8 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (vm + ·) (by decide)
    rw [place'] at word'
    rw [Spend.TxRead.count, Spend.TxRead.count, word']
  exact {
    tx := RV64.Legacy.spans_mono (fun x s => ⟨s.1, (same x s.2).1⟩) (h.tx.kept byte)
    lined := RV64.Legacy.aligned_after byte h.tx h.lined
    sized := h.sized.kept byte h.tx
    body := h.body.trans (h.tx.body byte).symm
    own := span_steady h.own same
    index := ⟨f0.trans h.index.1, count.symm ▸ h.index.2⟩
    version := f1.trans h.version
    mark := f2.trans h.mark
    cache := f3.trans h.cache }

/-- What the signature opcodes need, with calls for the signature caches that
`C` allows, one of which is the cache of the engine. -/
theorem SpendGiven.checksBy {C : Word → Prop} (h : SpendGiven p ctx vm I m mark sc)
    (image : LoopImage p I m) (r : Runtime p lib H f)
    (calls : OpCheckSig.Calls p lib H f.stack f.parse f.sha f.check f.ask I m C)
    (allowed : C sc) :
    CheckGiven p lib H f.stack f.parse f.sha f.check f.ask ctx vm ctx.index I m C where
  image := image.signing
  calls := calls
  stack := image.stack r
  cache := h.cache ▸ allowed
  index := ⟨h.index.1, rfl, by rw [BitVec.add_assoc]; exact h.index.2⟩
  tx := h.tx
  sized := h.sized
  body := h.body

/-- What the signature opcodes need, with no signature cache. -/
theorem SpendGiven.checks (h : SpendGiven p ctx vm I m mark) (image : LoopImage p I m)
    (r : Runtime p lib H f) :
    CheckGiven p lib H f.stack f.parse f.sha f.check f.ask ctx vm ctx.index I m :=
  h.checksBy image r (r.signing I m) rfl

/-- What the timelock opcodes need. -/
theorem SpendGiven.time (h : SpendGiven p ctx vm I m mark sc)
    (checks : checker.checkLockTime = ctx.checkLockTime ∧
      checker.checkSequence = ctx.checkSequence) : TimeGiven p I ctx checker vm m where
  tx := h.tx
  lined := h.lined
  body := h.body
  held := by
    have := h.own.field 0 8 (by decide)
    rwa [show vm + 72 + BitVec.ofNat 64 0 = vm + 72 from BitVec.add_zero _] at this
  index := h.index
  checks := checks

end BtcLean.Impl.ISA.X86.Loop
