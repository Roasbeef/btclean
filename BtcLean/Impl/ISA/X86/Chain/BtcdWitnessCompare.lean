import BtcLean.Impl.ISA.X86.Chain.BtcdBlockRoot
import BtcLean.Impl.ISA.X86.Chain.BtcdDoubleHash
import BtcLean.Impl.ISA.X86.Chain.Go.Weaken
import BtcLean.Impl.ISA.X86.Chain.WitnessLibs
import BtcLean.Impl.ISA.X86.Chain.WitnessState

/-!
  # The hash in btcd's ValidateWitnessCommitment on x86-64

  The function computes the root of the tree with the witnesses, writes it and the
  reserved value behind each other and hashes both.

  Checked claims:
  * `leads_equalNew`: `memequal` compares a new hash with one of the input.
  * `leads_moveText`: `memmove` copies an input.
  * `leads_witnessHash`: the function compares this hash with the commitment.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64.Go (Given Held Text)
open BtcLean.Impl.ISA.RV64.Chain (bytes_equal)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules
open BtcLean.Serialize (Codec)

variable {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
  {e : Nat} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- `memequal` compares a new hash with one of the input. -/
theorem leads_equalNew (lib : BlockLibrary G) {x y : List UInt8}
    (ready : Ready G S r m [] [(r 0, 32)] G.deep 0) (size : r 1 = 32#64)
    (shown : Shown (reads G.p) 1 (r 0, 32)) (one : Symbolic.Bytes m (r 0) x)
    (two : Text G.base S (r 3) y) (len : x.length = 32) (len' : y.length = 32) :
    Leads G.p G.lib ⟨0x4037a0#64, r, f, m, fs⟩
      (Returned G ⟨0x4037a0#64, r, f, m, fs⟩ [] 0 fun q _ =>
        (q 0).setWidth 8 = if x = y then 1#8 else 0#8) := by
  have own : Within S.I (r 3, 32) := len' ▸ two.own
  simp only [← bytes_equal one (two.bytes ready.world.still) len len']
  refine lib.memequal S r f m fs 32 { ready with
    separate := trivial
    shown := List.forall_mem_cons.mpr ⟨ready.shown _ (.head _),
      (ready.inputs (l' := [(r 3, 32)]) ?_).shown⟩ } size (by decide) shown (len' ▸ two.shown)
  exact fun s mem => List.mem_singleton.mp mem ▸ own

/-- `memmove` copies an input. -/
theorem leads_moveText (rt : Runtime G) {bytes : List UInt8} {n : Nat}
    (ready : Ready G S r m [(r 0, n)] [] G.deep 0) (size : r 1 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 32) (own : Owned (reads G.p) (writes G.p) 1 (r 0, n))
    (text : Text G.base S (r 3) bytes) (len : bytes.length = n) :
    Leads G.p G.lib ⟨0x490940#64, r, f, m, fs⟩
      (Returned G ⟨0x490940#64, r, f, m, fs⟩ [(r 0, n)] 0 fun _ heap =>
        Symbolic.Bytes heap (r 0) bytes) := by
  subst len
  refine (rt.memmove S r f m fs _ (ready.inputs ?_) size small own text.shown).mono fun s back =>
    back.imp fun _ heap copy => (text.bytes ready.world.still).copy le_rfl copy
  exact fun s mem => List.mem_singleton.mp mem ▸ text.own

set_option maxRecDepth 65536 in
/-- The commitment is at `d` and the reserved value at `p`. The function goes on at
`0x7b52f2` if the hash differs from the commitment and otherwise at `0x7b53b8`. -/
theorem leads_witnessHash {post : State → Prop} (libs : WitnessLibs G S)
    (room : WitnessRoom G c) {b : BtcLean.Block} (box : BlockBoxAt G S (c.u 0) b)
    (txs_ : c.txs = b.txs.val) (at_bs : ∀ i < c.txs.length,
      c.bs[i]? = some (S.data (S.data (c.u 0 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (pos : 0 < c.txs.length) (few : c.txs.length < 2 ^ 62)
    (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31 ∧ (Codec.encode tx).length < 2 ^ 32)
    (st : WitnessState G S c more (calcCost G c.txs + (3 * G.fee + e)) r m) {d p : Word}
    {v w : Bytes 32} (commitment : Text G.base S d v.val) (reserved : Text G.base S p w.val)
    (data : readLE m (c.u 4 + 18446744073709551512#64) 8 = d)
    (len : readLE m (c.u 4 + 18446744073709551472#64) 8 = 32#64)
    (item : readLE m (c.u 4 + 18446744073709551504#64) 8 = p)
    (bad : Sha256.sha256d ((Merkle.root (leaves true c.txs)).bytes ++ w.val) ≠ v.val →
      ∀ more q g heap h, WitnessState G S c more e q heap →
      Held G.base (c.u 4 + 18446744073709551304#64) heap (h, 32) →
      Shown (reads G.p) 1 (h, 32) → h ≠ 0#64 →
      Away (h, 32) (witnessRanges (c.u 4)) → q 0 = h → q 3 = 32#64 →
      readLE heap (c.u 4 + 18446744073709551512#64) 8 = d →
      readLE heap (c.u 4 + 18446744073709551472#64) 8 = 32#64 →
      Leads G.p G.lib ⟨0x7b52f2#64, q, g, heap, fs⟩ post)
    (good : Sha256.sha256d ((Merkle.root (leaves true c.txs)).bytes ++ w.val) = v.val →
      ∀ more q g heap, WitnessState G S c more e q heap →
      Leads G.p G.lib ⟨0x7b53b8#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b520d#64, r, f, m, fs⟩ post := by
  obtain ⟨rt, lib, mlib, digest, sort, gl, magic, types, types', type⟩ := libs
  witness_open room st
  obtain ⟨u, start, writes_, cost, bs, txs, hs⟩ := c
  dsimp only [SanityCall.A] at *
  have rootLen : (Merkle.root (leaves true txs)).bytes.length = 32 := Hash256.length_val _
  have wLen : w.val.length = 32 := w.2
  have vLen : v.val.length = 32 := v.2
  have ownp : Within S.I (p, 32) := wLen ▸ reserved.own
  have ownd : Within S.I (d, 32) := vLen ▸ commitment.own
  have shownd : Shown (reads G.p) 1 (d, 32) := vLen ▸ commitment.shown
  have items := box.txs
  rw [← txs_] at items
  xgo_run
  xgo_boxes leads_blockTransactions (b := b) with q heap ⟨at0, at3, cap, at1, fit, small⟩
  rw [← txs_] at at3
  xgo_run
  refine (fun call => call _ (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xgo_side))
    (?_ : ∀ k : Nat → Word, k 4 = u 4 + 18446744073709551304#64 →
      k 5 = u 4 + 18446744073709551608#64 → k 14 = G.thread → k 46 = 0#64 → k 47 = 0#64 →
      k 0 = S.data (u 0 + 72#64) → k 3 = BitVec.ofNat 64 txs.length → k 7 = 1#64 → Forward k →
      Leads G.p G.lib ⟨btcdAMD64MerkleRootBase, k, _, _, fs⟩ post)
  intro k at4 at5 at14 at46 at47 at0 at3 at7 clear
  refine leads_boxCall (ws := [(k 4 + 8#64, 64)]) (d := G.deep + 520)
    (cost := calcCost G txs) (out := fun _ _ heap => Symbolic.Bytes heap (k 4 + 8#64)
      (Merkle.root (leaves true txs)).bytes) now boxes cells (fun ready => ?_)
    (by region) (by region) (by xgo_side) below (by region) (by rw [at4]; region) clear at46 at47
    at4 at14 (by omega) (by rw [at4]; region) (by rw [at4]; region) (List.pairwise_singleton _ _)
    (by omega) ?_
  · exact leads_calcMerkleRoot (witness := true) rt mlib types types' merkle sizes ready
      (by rw [at4]; region) (at0 ▸ items) (at0 ▸ at_bs) at3 (by rw [at7]; rfl) pos few short
      (boxes.stores now.able (by region) (by region)).caches
  rw [at4]
  intro grown
  xgo_next q heap ⟨boxes, value⟩
  have other : p ≠ u 4 + 18446744073709551408#64 :=
    ne_of_apart (n := 32) (k := 32) (by region) (by decide) (by decide)
  xgo_run
  rw [ite_eq_right other]
  xgo_run
  xgo_boxes leads_moveText (n := 32) (bytes := w.val) rt with q heap last
  replace value : Symbolic.Bytes heap (u 4 + 18446744073709551376#64)
      ((Merkle.root (leaves true txs)).bytes ++ w.val) := by
    have front : Symbolic.Bytes heap (u 4 + 18446744073709551376#64)
        (Merkle.root (leaves true txs)).bytes := by xgo_hash value with rootLen
    refine Bytes.append front ?_
    rw [rootLen, BitVec.add_assoc]
    exact last
  clear last
  xgo_run
  have before := boxes.stores
    (m' := storeLE 8 heap (u 4 + 18446744073709551304#64) 0x7b529d#64) now.able
    (by region) (by region)
  replace boxes := id boxes
  xgo_boxes leads_doubleHashSlice (n := 64)
    (bytes := (Merkle.root (leaves true txs)).bytes ++ w.val) rt digest
    with h heap ⟨at3, at1, new, own, hash⟩
  · rw [List.length_append, rootLen, wLen]
  · exact value.same (by rw [List.length_append, rootLen, wLen]) (by region)
  rename_i clear
  replace boxes := before.grow boxes new
  clear before
  xgo_run
  have far : Away (h 0, 32) (witnessRanges (u 4)) := fun s mem => clear s (.tail _ mem)
  replace now := now.less (l' := (u 4, 8) :: (h 0, 32) :: witnessRanges (u 4))
    (fun s mem => ⟨s, mem, .refl⟩) (by region) (fun s mem => ⟨s, mem, .refl⟩) le_rfl le_rfl
  have some : h 0 ≠ 0#64 := new.ne_zero (by decide)
  have hashLen := Sha256.sha256d_length ((Merkle.root (leaves true txs)).bytes ++ w.val)
  xgo_boxes leads_equalNew
    (x := Sha256.sha256d ((Merkle.root (leaves true txs)).bytes ++ w.val)) (y := v.val) lib
    with q heap eq
  · exact hash.same hashLen (by region)
  have held := now.held _ (.tail _ (.head _))
  replace boxes := boxes.less (l' := witnessRanges (u 4)) (by region)
  by_cases same : Sha256.sha256d ((Merkle.root (leaves true txs)).bytes ++ w.val) = v.val
  · rw [ite_eq_left same] at eq
    xgo_run
    rw [ite_eq_right (by rw [eq]; decide)]
    exact good same _ _ _ _ (by xwitness_state)
  · rw [ite_eq_right same] at eq
    xgo_run
    rw [ite_eq_left (by rw [eq])]
    xgo_run 466
    refine bad same _ _ _ _ (h 0) (by xwitness_state) held (by region) some far (by xtx_fact)
      (by xtx_fact) (by xtx_fact) (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain
