import BtcLean.Impl.ISA.LeafGiven

/-!
  # The signature hash of a tapscript before the leaf is known

  The transaction and the spent outputs are in memory before btcd looks at the witness.
  The leaf hash and the annex come later.

  Checked claims:
  * These facts stay true while the inputs keep their values.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot (engineArgs)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The memory `m` holds the transaction of a spend, its spent outputs and the arguments of
the BIP341 signature hash. The engine is at `vm`. -/
structure LeafBase (p : Permissions) (I : Word → Prop) (m : Memory) (vm : Word)
    (spend : SpendContext) (most : Nat) : Prop where
  /-- The fields of the engine from the index of the input to the slice of the
  spent outputs. -/
  fields : Span (Seen p I) (vm + 72) 56
  /-- There is no signature cache. -/
  cache : readLE m (vm + 88) 8 = 0
  /-- The memory holds the transaction of the spend. -/
  body : spend.tx.body = TxRead.body m (vm + 8)
  /-- The arguments of the signature hash, for every hash type. -/
  hash : ∀ kind, Taproot.Given p I m (engineArgs m vm kind) kind spend.index spend.spentOutputs most
  /-- The services accept every stack item. -/
  most : 520 ≤ most

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory} {vm : Word}
  {spend : SpendContext} {most : Nat}

/-- These facts depend only on the inputs. -/
theorem LeafBase.steady (h : LeafBase p I m vm spend most)
    (same : ∀ x, I x → J x ∧ heap x = m x) : LeafBase p J heap vm spend most := by
  have kept : ∀ x, Seen p I x → heap x = m x := fun x s => (same x s.2).2
  have read (o : Nat) (fits : o + 8 ≤ 56) :
      readLE heap (vm + word (72 + o)) 8 = readLE m (vm + word (72 + o)) 8 := by
    have := Taproot.read_kept kept (h.fields.field o 8 fits)
    rwa [BitVec.add_assoc, show (72 : Word) + BitVec.ofNat 64 o = word (72 + o) from
      (BitVec.ofNat_add 72 o).symm] at this
  have args (kind : UInt8) : engineArgs heap vm kind = engineArgs m vm kind := by
    simp only [engineArgs, show readLE heap (vm + 96) 8 = _ from read 24 (by decide),
      show readLE heap (vm + 72) 8 = _ from read 0 (by decide),
      show readLE heap (vm + 104) 8 = _ from read 32 (by decide),
      show readLE heap (vm + 112) 8 = _ from read 40 (by decide)]
    rfl
  exact {
    fields := h.fields.mono fun x s => ⟨s.1, (same x s.2).1⟩
    cache := (read 16 (by decide)).trans h.cache
    body := h.body.trans ((h.hash 0).tx.body kept).symm
    hash := fun kind => by
      rw [args]
      exact (h.hash kind).kept (fun x mem => (same x mem).2) fun x mem => (same x mem).1
    most := h.most }

end BtcLean.Impl.ISA.Loop
