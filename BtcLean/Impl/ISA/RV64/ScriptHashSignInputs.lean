import BtcLean.Impl.ISA.RV64.OpCheckSigStatic
import BtcLean.Impl.ISA.RV64.SigCacheAllowed
import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Impl.ISA.Spend.BodySized
import BtcLean.Impl.ISA.Spend.TxRead
import BtcLean.Script.Spend.SpendContext

/-!
  # The fields that OP_CHECKSIG reads in a redeem script on RV64

  Checked claims:
  * The record holds as long as the inputs and these fields do.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized count entry)

/-- The engine in the memory `heap` checks an input of the transaction with the
header at `txs`. The transaction is an input of the loop, and `m` holds its
bytes. -/
structure SignInputs (p : Permissions) (V : Service) (I : Word → Prop) (old vm txs : Word)
    (flags : Script.Flags) (ctx : SpendContext) (m heap : Memory) (w : Bool := false) :
    Prop where
  /-- The flags. -/
  flags : readLE heap (vm + word 0) 4 = Spend.flagWord flags
  /-- The transaction header is a copy. -/
  copied : ∀ k : Fin 8, readLE heap (vm + word (8 + 8 * k.val)) 8 =
    readLE m (txs + BitVec.ofNat 64 (8 * k.val)) 8
  /-- The index of the signed input. -/
  index : readLE heap (vm + word 72) 8 = word ctx.index
  /-- The signature cache is one that the check allows. -/
  cache : SigCache.Allowed p V.allows (OpCheckSig.Far p I old) m (readLE heap (vm + word 88) 8)
  /-- The kind of the script, and no Taproot context. -/
  route : Execute.Route w vm heap ∧ readLE heap (vm + word 424) 8 = 0
  /-- The transaction can be read. -/
  spans : Spans (OpCheckSig.Far p I old) m txs
  /-- Its parts are aligned. -/
  aligned : Aligned m txs
  /-- Its scripts fit their capacities. -/
  sized : Sized m txs
  /-- It is the transaction of the rule. -/
  body : Spend.TxRead.body m txs = ctx.tx.body
  /-- The index is valid. -/
  valid : ctx.index < ctx.tx.body.inputs.val.length

variable {p : Permissions} {V : Service} {I J : Word → Prop} {old vm txs : Word}
  {flags : Script.Flags} {ctx : SpendContext} {m heap m' heap' : Memory} {w : Bool}

/-- The alignment depends only on the bytes of the transaction. -/
theorem aligned_kept {P : Word → Prop} {base : Word} (h : Aligned m base)
    (same : ∀ x, P x → heap x = m x) (span : Spans P m base) : Aligned heap base := by
  have field (off : Nat) (fits : off + 8 ≤ 64) :=
    Spend.TxRead.Spans.keep same (span.header.field off 8 fits)
  have count_ (off : Nat) (fits : off + 16 ≤ 64) : count heap (base + word off) =
      count m (base + word off) := by
    rw [count, count, BitVec.add_assoc, show word off + 8 = word (off + 8) from
      BitVec.ofNat_add_ofNat off 8]
    exact congrArg BitVec.toNat (field (off + 8) (by omega))
  have entry_ (b : Word) (ptr : readLE heap b 8 = readLE m b 8)
      (table : Span P (readLE m b 8) (8 * count m b)) (j : Nat) (lt : j < count m b) :
      entry heap b j = entry m b j := by
    rw [entry, entry, ptr]
    exact Spend.TxRead.Spans.keep same (table.field (8 * j) 8 (by omega))
  have ip := field 8 (by decide)
  have op := field 32 (by decide)
  have ic := count_ 8 (by decide)
  have oc := count_ 32 (by decide)
  exact {
    header := h.header
    ins := by rw [show readLE heap (base + 8) 8 = _ from ip]; exact h.ins
    outs := by rw [show readLE heap (base + 32) 8 = _ from op]; exact h.outs
    input := fun j hj => by
      rw [show count heap (base + 8) = _ from ic] at hj
      exact (congrArg (BitVec.toNat · % 8) (entry_ _ ip span.ins j hj)).trans (h.input j hj)
    output := fun j hj => by
      rw [show count heap (base + 32) = _ from oc] at hj
      exact (congrArg (BitVec.toNat · % 8) (entry_ _ op span.outs j hj)).trans (h.output j hj) }

/-- The transaction with more inputs. -/
theorem _root_.BtcLean.Impl.ISA.Spend.TxRead.Spans.widen {base : Word}
    (h : Spans (OpCheckSig.Far p I old) m base) (wide : ∀ x, I x → J x) :
    Spans (OpCheckSig.Far p J old) m base := by
  have far (x : Word) (h : OpCheckSig.Far p I old x) : OpCheckSig.Far p J old x :=
    ⟨h.read, wide x h.live, h.away⟩
  exact ⟨h.header.mono far, h.ins.mono far, h.outs.mono far, fun j hj => (h.input j hj).mono far,
    fun j hj => (h.output j hj).mono far, fun j hj => (h.unlock j hj).mono far,
    fun j hj => (h.lock j hj).mono far⟩

/-- A later memory with the same inputs and the same fields. -/
theorem SignInputs.later (h : SignInputs p V I old vm txs flags ctx m heap w)
    (same : ∀ x, I x → m' x = m x) (wide : ∀ x, I x → J x)
    (field : ∀ off k, off + k ≤ 104 ∨ 384 ≤ off ∧ off + k ≤ 440 →
      readLE heap' (vm + word off) k = readLE heap (vm + word off) k) :
    SignInputs p V J old vm txs flags ctx m' heap' w := by
  have keep (x : Word) (far : OpCheckSig.Far p I old x) : m' x = m x := same x far.live
  have spans := h.spans.kept keep
  exact {
    flags := (field 0 4 (by decide)).trans h.flags
    copied := fun k => (field (8 + 8 * k.val) 8 (by omega)).trans ((h.copied k).trans
      (Spend.TxRead.Spans.keep keep (h.spans.header.field (8 * k.val) 8 (by omega))).symm)
    index := (field 72 8 (by decide)).trans h.index
    cache := by
      rw [field 88 8 (by decide)]
      exact h.cache.now (fun x far => ⟨far.read, wide x far.live, far.away⟩) keep
    route := ⟨h.route.1.kept fun off at_ => field off 8 (by omega),
      (field 424 8 (by decide)).trans h.route.2⟩
    spans := spans.widen wide
    aligned := aligned_kept h.aligned keep h.spans
    sized := h.sized.kept keep h.spans
    body := (h.spans.body keep).trans h.body
    valid := h.valid }

end BtcLean.Impl.ISA.RV64.ScriptHash
