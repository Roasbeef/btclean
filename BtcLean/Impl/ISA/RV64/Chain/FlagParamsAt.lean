import BtcLean.Consensus.Activation.ScriptFlags
import BtcLean.Impl.ISA.RV64.Chain.FlagTreeAt

/-!
  # The parameters of the script flags in the memory of Core

  Core reads the exceptions and the heights of the buried deployments from the
  object `Consensus::Params`. The node writes it at the start and never
  changes it.

  Checked claims:
  * `FlagParamsAt.frozen`: the parameters survive changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

/-- The parameters of the chain at `a` that the function reads. -/
structure FlagParamsAt (p : Permissions) (a : Word) (c : ScriptFlagParams) (t : FlagTree)
    (m : Memory) : Prop where
  /-- The header of the map and the heights. -/
  given : Given p 8 (a + 48#64, 96)
  /-- The first node of the map. -/
  root : readLE m (a + 56#64) 8 = t.root
  /-- The nodes. -/
  tree : t.At p (a + 48#64) m
  /-- Their order. -/
  sorted : t.Sorted
  /-- The map has the exceptions of the specification. -/
  same : ∀ x, (t.rows.map Prod.snd).lookup x = c.exceptions.lookup x
  /-- The heights fit a signed number of 32 bits. -/
  small : c.checkLockTimeVerifyHeight < 2 ^ 31 ∧ c.derSigHeight < 2 ^ 31 ∧
    c.checkSequenceVerifyHeight < 2 ^ 31 ∧ c.segwitHeight < 2 ^ 31
  /-- The height for `CHECKLOCKTIMEVERIFY`. -/
  lockTime : readLE m (a + 124#64) 4 = BitVec.ofNat 64 c.checkLockTimeVerifyHeight
  /-- The height for strict signatures. -/
  strict : readLE m (a + 128#64) 4 = BitVec.ofNat 64 c.derSigHeight
  /-- The height for `CHECKSEQUENCEVERIFY`. -/
  sequence : readLE m (a + 132#64) 4 = BitVec.ofNat 64 c.checkSequenceVerifyHeight
  /-- The height for the null dummy rule. -/
  segwit : readLE m (a + 136#64) 4 = BitVec.ofNat 64 c.segwitHeight

variable {p : Permissions} {a : Word} {m heap : Memory} {c : ScriptFlagParams} {t : FlagTree}

/-- The parameters survive changes of writable bytes. -/
theorem FlagParamsAt.frozen (h : FlagParamsAt p a c t m) (keep : Frozen p m heap) :
    FlagParamsAt p a c t heap := by
  have field (o k : Nat) (fit : o + k ≤ 96) :
      readLE heap (a + word (48 + o)) k = readLE m (a + word (48 + o)) k := by
    have := h.given.field keep o k fit
    rwa [BitVec.add_assoc, show 48#64 + word o = word (48 + o) from (BitVec.ofNat_add ..).symm]
      at this
  exact { h with
    root := (field 8 8 (by decide)).trans h.root
    tree := h.tree.frozen keep
    lockTime := (field 76 4 (by decide)).trans h.lockTime
    strict := (field 80 4 (by decide)).trans h.strict
    sequence := (field 84 4 (by decide)).trans h.sequence
    segwit := (field 88 4 (by decide)).trans h.segwit }

end BtcLean.Impl.ISA.RV64.Chain
