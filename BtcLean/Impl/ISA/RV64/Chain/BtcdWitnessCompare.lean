import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockRoot
import BtcLean.Impl.ISA.RV64.Chain.BtcdDoubleHash
import BtcLean.Impl.ISA.RV64.Chain.WitnessLibs
import BtcLean.Impl.ISA.RV64.Chain.WitnessState

/-!
  # The hash in btcd's ValidateWitnessCommitment on RV64

  The function computes the root of the tree with the witnesses, writes it and the
  reserved value behind each other and hashes both.

  Checked claims:
  * `leads_equalNew`: `memequal` compares a new hash with one of the input.
  * `leads_moveText`: `memmove` copies an input.
  * `leads_witnessHash`: the function compares this hash with the commitment.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory}

/-- `memequal` compares a new hash with one of the input. -/
theorem leads_equalNew (lib : BlockLibrary G) {x y : List UInt8}
    (ready : Ready G S r m [] [(r 10, 32)] G.deep 0) (size : r 12 = 32#64)
    (shown : Shown G.p.readable 1 (r 10, 32)) (one : Symbolic.Bytes m (r 10) x)
    (two : Text G S (r 11) y) (len : x.length = 32) (len' : y.length = 32) :
    Leads G.p G.lib ⟨0x12570#64, r, m⟩
      (Returned G ⟨0x12570#64, r, m⟩ [] 0 fun q _ => q 10 = if x = y then 1#64 else 0#64) := by
  have own : Within S.I (r 11, 32) := len' ▸ two.own
  simp only [← bytes_equal one (two.bytes ready.world.still) len len']
  refine lib.memequal S r m 32 { ready with
    separate := trivial
    shown := List.forall_mem_cons.mpr ⟨ready.shown _ (.head _),
      (ready.inputs (l' := [(r 11, 32)]) ?_).shown⟩ } size (by decide) shown (len' ▸ two.shown)
  exact fun s mem => List.mem_singleton.mp mem ▸ own

/-- `memmove` copies an input. -/
theorem leads_moveText (rt : Runtime G) {bytes : List UInt8} {n : Nat}
    (ready : Ready G S r m [(r 10, n)] [] G.deep 0) (size : r 12 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 32) (own : Owned G.p.readable G.p.writable 1 (r 10, n))
    (text : Text G S (r 11) bytes) (len : bytes.length = n) :
    Leads G.p G.lib ⟨0x81fc0#64, r, m⟩
      (Returned G ⟨0x81fc0#64, r, m⟩ [(r 10, n)] 0 fun _ heap =>
        Symbolic.Bytes heap (r 10) bytes) := by
  subst len
  refine (rt.memmove S r m _ (ready.inputs ?_) size small own text.shown).mono fun s back =>
    back.imp fun _ heap copy => (text.bytes ready.world.still).copy le_rfl copy
  exact fun s mem => List.mem_singleton.mp mem ▸ text.own

set_option maxRecDepth 65536 in
/-- The commitment is at `d` and the reserved value at `p`. The function goes on at
`0x2ed234` if the hash differs from the commitment and otherwise at `0x2ed2ae`. -/
theorem leads_witnessHash {post : Btcd.RiscV.State → Prop} (libs : WitnessLibs G S)
    (room : WitnessRoom G c) {b : BtcLean.Block} (box : BlockBoxAt G S (c.r 10) b)
    (txs : c.txs = b.txs.val) (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (S.data (c.r 10 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (pos : 0 < c.txs.length) (few : c.txs.length < 2 ^ 62)
    (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32)
    (st : WitnessState G S c more (calcCost G c.txs + (3 * G.fee + e)) r m) {d p : Word}
    {v w : Bytes 32} (commitment : Text G S d v.val) (reserved : Text G S p w.val)
    (data : readLE m (c.sp + 208#64) 8 = d) (len : readLE m (c.sp + 168#64) 8 = 32#64)
    (item : readLE m (c.sp + 200#64) 8 = p)
    (bad : Sha256.sha256d ((Merkle.root (leaves true c.txs)).bytes ++ w.val) ≠ v.val →
      ∀ more q heap h, WitnessState G S c more e q heap → Held G c.sp heap (h, 32) →
      Shown G.p.readable 1 (h, 32) → h ≠ 0#64 →
      Away (h, 32) [(c.sp, 304), (c.sp + 312#64, 8)] → q 10 = h → q 11 = 32#64 →
      readLE heap (c.sp + 208#64) 8 = d → readLE heap (c.sp + 168#64) 8 = 32#64 →
      Leads G.p G.lib ⟨0x2ed234#64, q, heap⟩ post)
    (good : Sha256.sha256d ((Merkle.root (leaves true c.txs)).bytes ++ w.val) = v.val →
      ∀ more q heap, WitnessState G S c more e q heap →
      Leads G.p G.lib ⟨0x2ed2ae#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2ed15a#64, r, m⟩ post := by
  obtain ⟨rt, lib, msg, digest, sort, gl, magic, types, types', type, table⟩ := libs
  obtain ⟨now, boxes, ⟨jumps, code, merkle, sizes⟩, top, thread, back, self⟩ := st
  have frame := room.frame
  have args := room.args
  have still := now.world.still
  have skirts := now.skirts
  have items := box.txs
  rw [← txs] at items
  go_run
  go_boxes leads_blockTransactions (b := b) with q heap ⟨at10, at11, cap, at12, fit, small⟩
  rw [← txs] at at11
  go_run
  refine (fun call => call _ (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
    (by tx_fact)) (?_ : ∀ u : Nat → Word, u 1 = 0x2ed166#64 → u 2 = c.sp → u 27 = G.thread →
      u 10 = S.data (c.r 10 + 72#64) → u 11 = BitVec.ofNat 64 c.txs.length → u 13 = 1#64 →
      Leads G.p G.lib ⟨btcdRV64MerkleRootBase, u, _⟩ post)
  intro u ret top thread at10 at11 at13
  refine leads_boxCall (ws := [(u 2 + 8#64, 64)]) (d := G.deep + 504)
    (cost := calcCost G c.txs) (out := fun _ _ heap => Symbolic.Bytes heap (u 2 + 8#64)
      (Merkle.root (leaves true c.txs)).bytes) now boxes (fun ready => ?_) .refl (by region)
    (by rw [ret]; decide) top thread (by omega) (by rw [top]; region) (by rw [top]; region)
    (List.pairwise_singleton _ _) (by omega) ?_
  · exact leads_calcMerkleRoot (witness := true) rt msg types types' table jumps merkle sizes
      ready (by rw [top]; region) (at10 ▸ items) (at10 ▸ at_bs) at11 at13 pos few short boxes.caches
  rw [top, ret]
  · intro new q heap top thread was now still spares ⟨boxes, value⟩ frozen
    rv_transport frozen
    replace skirts := now.skirts
    go_run 176
    go_copy heap
    replace value : Symbolic.Bytes heap (c.sp + 136#64)
        (Merkle.root (leaves true c.txs)).bytes := value.copy (Hash256.length_val _).le copy
    clear copy
    go_run 254
    go_zero heap
    go_run
    have rootLen : (Merkle.root (leaves true c.txs)).bytes.length = 32 := Hash256.length_val _
    have wLen : w.val.length = 32 := w.2
    have vLen : v.val.length = 32 := v.2
    have ownp : Within S.I (p, 32) := wLen ▸ reserved.own
    have shownp : Shown G.p.readable 1 (p, 32) := wLen ▸ reserved.shown
    have ownd : Within S.I (d, 32) := vLen ▸ commitment.own
    have shownd : Shown G.p.readable 1 (d, 32) := vLen ▸ commitment.shown
    go_boxes rt.memmove _ _ _ 32 with u heap copy
    replace value : Symbolic.Bytes heap (c.sp + 72#64) (Merkle.root (leaves true c.txs)).bytes :=
      (value.same rootLen (by region)).copy rootLen.le copy
    clear copy
    have other : p ≠ c.sp + 104#64 :=
      ne_of_apart (n := 32) (k := 32) (by region) (by decide) (by decide)
    go_run
    rw [ite_eq_right other]
    go_run
    go_boxes leads_moveText (n := 32) (bytes := w.val) rt with u heap last
    replace value : Symbolic.Bytes heap (c.sp + 72#64)
        ((Merkle.root (leaves true c.txs)).bytes ++ w.val) :=
      Bytes.append (value.same rootLen (by region)) (by
        rw [rootLen, BitVec.add_assoc]
        exact last)
    clear last
    go_run
    have before := boxes
    replace boxes := before
    go_boxes leads_doubleHashSlice (n := 64)
      (bytes := (Merkle.root (leaves true c.txs)).bytes ++ w.val) rt digest
      with h heap ⟨at11, at12, new, own, hash⟩
    · rw [List.length_append, rootLen, wLen]
    replace boxes := before.grow boxes new
    clear before
    go_run
    have some : h 10 ≠ 0#64 := new.ne_zero (by decide)
    have hashLen := Sha256.sha256d_length ((Merkle.root (leaves true c.txs)).bytes ++ w.val)
    go_boxes leads_equalNew
      (x := Sha256.sha256d ((Merkle.root (leaves true c.txs)).bytes ++ w.val)) (y := v.val) lib
      with u heap eq
    · exact hash.same hashLen (by region)
    have held := now.held _ (.head _)
    replace boxes := boxes.less (l' := [(c.sp, 304), (c.sp + 312#64, 8)]) (by region)
    by_cases same : Sha256.sha256d ((Merkle.root (leaves true c.txs)).bytes ++ w.val) = v.val
    · rw [ite_eq_left same] at eq
      go_run 494
      exact good same _ _ _ (by witness_state)
    · rw [ite_eq_right same] at eq
      go_run 372
      refine bad same _ _ _ (h 10) (by witness_state) held (by region) some ‹_› (by tx_fact)
        (by tx_fact) (by tx_fact) (by tx_fact)

end BtcLean.Impl.ISA.RV64.Chain
