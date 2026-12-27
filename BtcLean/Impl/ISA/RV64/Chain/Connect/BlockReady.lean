import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Site

/-!
# A block that `ConnectBlock` can pass to `CheckBlock`

`CheckBlock.Site` describes a call of `CheckBlock` with its registers and its stack. This module has
the part about the objects, which `ConnectBlock` gets from its own caller.

Checked claims:

* `BlockReady.renew`: the objects survive steps that leave the flags valid and the state fresh.
* `BlockReady.after`: the objects survive steps that leave the flags and the state alone.
* `BlockReady.site`: a call with these objects is a call that `CheckBlock` admits.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {pow : Consensus.PowParams} {b : BtcLean.Block}
  {a s c : Word} {m heap : Memory} {T : List (Word × Nat)} {k : Nat} {r : Nat → Word}

/-- The block at `a`, the state at `s` and the parameters at `c`. -/
structure BlockReady (p : Permissions) (H : Heap (Data p)) (pow : Consensus.PowParams)
    (b : BtcLean.Block) (a s c : Word) (m : Memory) : Prop where
  /-- The header of the block. -/
  header : HeaderAt p a b.header m
  /-- The transactions of the block. -/
  txs : TxsAt p (a + 80#64) b.txs.val m
  /-- The flag for a block that has passed all checks. -/
  passed : Flag p H (a + 104#64) (CheckBlock.Passed pow b) m
  /-- The flag for the merkle root. -/
  rooted : Flag p H (a + 106#64) b.MerkleChecked m
  /-- The flags are not in the state. -/
  flagState : Apart (s, 72) (a + 104#64, 3)
  /-- The parameters. -/
  params : PowParamsAt p c pow m
  /-- The network has no signatures on its blocks. -/
  unsigned : Given p 1 (c + 336#64, 1) ∧ readLE m (c + 336#64) 1 = 0#64
  /-- The state has no verdict yet. -/
  state : FreshState p H s m
  /-- The texts for the rejection of the header. -/
  headerTexts : Constant p coreRV64HeaderTextsBase coreRV64HeaderTexts m
  /-- The texts for the rejections of the merkle root. -/
  rootTexts : Constant p coreRV64RootTextsBase coreRV64RootTexts m
  /-- The texts for the rejections of a transaction. -/
  txTexts : Constant p coreRV64TransactionTextsBase coreRV64TransactionTexts m
  /-- The texts for the rejections of the block. -/
  texts : Constant p coreRV64BlockTextsBase coreRV64BlockTexts m
  /-- The inverses for the sizes of the records. -/
  inverses : Inverses p m
  /-- The maximum amount. -/
  money : MoneyLimit p m
  /-- The number of transactions is not too large for the merkle tree. -/
  few : 64 * b.txs.val.length ≤ largeLimit
  /-- The block is much smaller than the address space. -/
  small : b.strippedSize < 2 ^ 62

/-- The objects survive steps that leave the flags valid and the state fresh. -/
theorem BlockReady.renew (h : BlockReady p H pow b a s c m) (same : Frozen p m heap)
    (passed : Flag p H (a + 104#64) (CheckBlock.Passed pow b) heap)
    (rooted : Flag p H (a + 106#64) b.MerkleChecked heap) (state : FreshState p H s heap) :
    BlockReady p H pow b a s c heap := by
  obtain ⟨given, zero⟩ := h.unsigned
  exact { h with
    header := h.header.frozen same
    txs := VectorAt.frozen h.txs same
    passed := passed
    rooted := rooted
    params := h.params.frozen same
    unsigned := ⟨given, (given.first same 1 (by decide)).trans zero⟩
    state := state
    headerTexts := h.headerTexts.frozen same
    rootTexts := h.rootTexts.frozen same
    txTexts := h.txTexts.frozen same
    texts := h.texts.frozen same
    inverses := h.inverses.frozen same
    money := h.money.frozen same }

/-- The objects survive steps that leave the flags and the state alone. -/
theorem BlockReady.after (h : BlockReady p H pow b a s c m) (same : Frozen p m heap)
    (flags : Copy m heap (a + 104#64) (a + 104#64) 3) (state : Copy m heap s s 72)
    (taken : H.Owned heap (a + 104#64) 3) (taken' : H.Owned heap s 72) :
    BlockReady p H pow b a s c heap := by
  obtain ⟨object, -, mode, reason, message⟩ := h.state
  refine h.renew same
    ⟨h.passed.own, taken_part taken (by region), fun set => h.passed.value ?_⟩
    ⟨h.rooted.own, taken_part taken (by region), fun set => h.rooted.value ?_⟩
    ⟨object, taken', by rv_fact, by rv_fact, by rv_fact⟩
  · rwa [read_copied (copy_head flags (k := 1) (by decide))] at set
  · have : Copy m heap (a + 106#64) (a + 106#64) 1 := by
      have := copy_slice (o := 2) (k := 1) flags (by decide)
      rwa [BitVec.add_assoc] at this
    rwa [read_copied this] at set

/-- A call with these objects is one that `CheckBlock` admits. -/
theorem BlockReady.site (h : BlockReady p H pow b (r 10) (r 11) (r 12) m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 16752#64, 16752))
    (taken : H.Owned m (r 2 - 16752#64) 16752)
    (flagGap : Apart (r 2 - 16752#64, 16752) (r 10 + 104#64, 3))
    (stateGap : Apart (r 2 - 16752#64, 16752) (r 11, 72)) : CheckBlock.Site p H pow b r m where
  __ := h
  link := link
  stack := stack
  stackTaken := taken
  flagGap := flagGap
  stateGap := stateGap

end BtcLean.Impl.ISA.RV64.Chain
