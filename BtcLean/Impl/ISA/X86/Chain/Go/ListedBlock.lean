import BtcLean.Impl.ISA.RV64.Chain.Go.ListedBlock
import BtcLean.Impl.ISA.X86.Chain.Go.BlockBoxAt

/-!
  # A block after the first call of Block.Transactions on x86-64

  From here on no function changes the new slice, its array and the new
  structures, except for the caches in the structures. The rules about the list
  are those of RV64, because the layout is the same.

  Checked claims:
  * `extends_header`, `extends_block`, `extends_listed`: more inputs keep a
    header and a block.
  * `list_block`: the block has a complete list of transactions.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S S' : Given} {m heap : Memory} {a d : Word} {bs : List Word}

/-- More inputs keep a header. -/
theorem extends_header {h : BlockHeader} (e : Extends S S') (x : X86.Go.HeaderAt G S a h) :
    X86.Go.HeaderAt G S' a h where
  shown := x.shown
  own := e.within x.own
  version := (e.read (x.own.part (by region))).trans x.version
  previous := e.text x.previous
  root := e.text x.root
  nanos := (e.read (x.own.part (by region))).trans x.nanos
  time := (e.read (x.own.part (by region))).trans x.time
  zone := by rw [e.read (x.own.part (by region))]; exact x.zone
  bits := (e.read (x.own.part (by region))).trans x.bits
  nonce := (e.read (x.own.part (by region))).trans x.nonce

/-- More inputs keep a block. -/
theorem extends_block {b : BtcLean.Block} (e : Extends S S') (h : X86.Go.BlockAt G S a b) :
    X86.Go.BlockAt G S' a b := by
  have own := h.own
  exact {
    shown := h.shown
    own := e.within own
    header := extends_header e h.header
    count := e.slice (own.part (by region)) h.count
    txs := by
      rw [e.data (own.part (by region))]
      exact e.pointers (fun _ _ => e.tx) h.txs }

/-- More inputs keep a structure btcutil.Block with its list. -/
theorem extends_listed {b : BtcLean.Block} (e : Extends S S') (h : X86.Go.BlockBoxAt G S a b) :
    X86.Go.BlockBoxAt G S' a b where
  shown := h.shown
  own := e.within h.own
  own' := e.within h.own'
  msg := by
    rw [e.data h.own]
    exact extends_block e h.msg
  count := e.slice (h.own'.part (by region)) h.count
  txs := by
    rw [e.data (h.own'.part (by region))]
    exact e.pointers (fun _ _ => e.box) h.txs
  complete := (e.read (h.own'.part (by region))).trans h.complete

/-- The block has a complete list. -/
theorem list_block {b : BtcLean.Block} (list : NewTxList G.base S m heap a d bs b.txs.val)
    (still : Still S.I S.start heap) (shown : Shown (reads G.p) 8 (a, 104))
    (own : Within S.I (a, 32)) (msg : X86.Go.BlockAt G S (S.data a) b) :
    X86.Go.BlockBoxAt G (S.keep heap (listedRanges a d b.txs.val.length bs)) a b := by
  have more : Extends S (S.keep heap (listedRanges a d b.txs.val.length bs)) := extends_keep still
  have length : bs.length = b.txs.val.length := list.boxes.boxes.length_eq
  have small := msg.count.small
  have start : (S.keep heap (listedRanges a d b.txs.val.length bs)).data (a + 72#64) = d := list.ptr
  refine ⟨shown, more.within (own.part (by region)), keep_within List.mem_cons_self, ?_, ?_, ?_,
    list.flag⟩
  · rw [more.data (own.part (by region))]
    exact extends_block more msg
  · refine ⟨?_, small, _, ?_, le_rfl, small⟩
    · rw [BitVec.add_assoc]
      exact list.len
    · rw [BitVec.add_assoc]
      exact list.cap
  · rw [start]
    exact list.rows still small

end BtcLean.Impl.ISA.X86.Go
