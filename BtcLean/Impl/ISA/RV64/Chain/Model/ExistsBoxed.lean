import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes
import BtcLean.Impl.ISA.RV64.Chain.Model.BoxLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.BoxedCall
import BtcLean.Impl.ISA.RV64.Chain.Model.ExtendTables
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsMerkle

/-!
  # A btcutil.Block in the memory of the simple program

  Checked claims:
  * `restAt_length`: the other inputs come last.
  * `exists_boxed_in`, `exists_boxed`: for each block of moderate size there is a memory with this
    block, its btcutil.Tx structures with empty caches, a limit and any other
    inputs, from which a function can start.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide

/-- The address of the pointers to the structures btcutil.Tx. -/
def linksAt (limit : Nat) : Nat := 0x0f001068 + (bigBytes 0x0f001068 limit).length

/-- The address of the wire.MsgBlock. -/
def msgAt (limit : Nat) (b : BtcLean.Block) : Nat := linksAt limit + 8 * b.txs.val.length

/-- The address of the stored bytes of the transactions. -/
def rawsAt (limit : Nat) (b : BtcLean.Block) : Nat :=
  msgAt limit b + (blockBytes (msgAt limit b) b).length

/-- The address of other inputs. -/
def restAt (limit : Nat) (b : BtcLean.Block) : Nat :=
  rawsAt limit b + (raws (rawsAt limit b) b.txs.val).length

/-- The structure btcutil.Block. Its slice of transactions is complete. -/
def blockBox (limit : Nat) (b : BtcLean.Block) : List (BitVec 8) :=
  le 8 (msgAt limit b) ++ (le 64 0 ++ (sliceBytes (linksAt limit) b.txs.val.length ++
    (le 1 1 ++ le 7 0)))

/-- The structure, the limit, the pointers, the block, the stored bytes and other inputs. -/
def boxedInput (limit : Nat) (b : BtcLean.Block) (more : List (BitVec 8)) : List (BitVec 8) :=
  blockBox limit b ++ (bigBytes 0x0f001068 limit ++ (boxLinks 0 b.txs.val.length ++
    (blockBytes (msgAt limit b) b ++ (raws (rawsAt limit b) b.txs.val ++ more))))

/-- The layout of a big integer has whole words. -/
theorem bigBytes_length (a v : Nat) : (bigBytes a v).length = 32 + 8 * digits v := by
  simp only [bigBytes, List.length_append, le_length, sliceBytes_length]
  omega

/-- The layout of a block ends with the transactions. -/
theorem Holds.bodies {S : Given} {a : Nat} {b : BtcLean.Block} (h : Holds S a (blockBytes a b)) :
    Holds S (a + 128 + 8 * b.txs.val.length)
      (Model.bodies txBytes (a + 128 + 8 * b.txs.val.length) b.txs.val) := by
  have one : (b.header.prevBlockHash.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.prevBlockHash.2
  have two : (b.header.merkleRoot.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.merkleRoot.2
  have last := h.right.right.right.right.right.right.right.right.right.right.right
  rw [heads_length (k := 8) fun _ _ => le_length] at last
  simpa only [one, two, le_length, sliceBytes_length, Nat.add_assoc, Nat.reduceAdd] using last

/-- The other inputs come last. -/
theorem restAt_length (limit : Nat) (b : BtcLean.Block) (more : List (BitVec 8)) :
    restAt limit b + more.length = 0x0f001000 + (boxedInput limit b more).length := by
  have one : linksAt limit = 0x0f001068 + (32 + 8 * digits limit) := by
    rw [linksAt, bigBytes_length]
  have two : msgAt limit b = linksAt limit + 8 * b.txs.val.length := rfl
  have three : rawsAt limit b = msgAt limit b + (blockBytes (msgAt limit b) b).length := rfl
  simp only [restAt, boxedInput, blockBox, List.length_append, bigBytes_length, boxLinks_length,
    le_length, sliceBytes_length]
  omega

/-- There is a memory with these inputs. -/
theorem exists_boxed_in {serve : Word → State → State} (box : BoxLibrary serve)
    (b : BtcLean.Block) (limit : Nat) (less : limit < 2 ^ 256)
    (more : List (BitVec 8)) (few : b.txs.val.length ≤ 0x1000)
    (small : (boxedInput limit b more).length ≤ 0x100000) (q : Nat → Word)
    {spill depth cost : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : cost ≤ 0x8000000) :
    ∃ (S : Given) (r : Nat → Word) (bs : List Word),
      (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 27 → r k = q k) ∧
      BoxedCall S r bs b 0x0f001000#64 0x0f001068#64 limit (restAt limit b) more spill depth
        cost (program serve) := by
  have small' : (boxedInput limit b more).toArray.size ≤ 0x100000 := by simpa using small
  have fit := images_fit small'
  generalize hn : b.txs.val.length = n at few
  have sizes : linksAt limit = 0x0f001068 + (32 + 8 * digits limit) := by
    rw [linksAt, bigBytes_length]
  have at_c : msgAt limit b = linksAt limit + 8 * n := by rw [msgAt, hn]
  have shorts : (boxedInput limit b more).length = 104 + (32 + 8 * digits limit) + 8 * n +
      (blockBytes (msgAt limit b) b).length + (raws (rawsAt limit b) b.txs.val).length +
      more.length := by
    simp only [boxedInput, blockBox, List.length_append, bigBytes_length, boxLinks_length,
      le_length, sliceBytes_length, hn]
    omega
  generalize hl : boxBodies (msgAt limit b + 128 + 8 * b.txs.val.length) (rawsAt limit b)
    b.txs.val = l
  have len : l.length = 64 * n := by rw [← hl, boxBodies_length, hn]
  have frozen := boxed_frozen (parts := parts (boxedInput limit b more).toArray) (n := n) (l := l)
  have extend := boxed_extend (n := n) (l := l) fit
  have start {rs} := boxed_ready (rs := rs) (serve := serve)
    (n := n) (l := l)
    (r := fun k => if k = 1 then 0#64 else if k = 2 then 0x28000000#64 else if k = 27 then
      0x0f000000#64 else q k) (depth := 0x1000 + depth)
    (cost := cost) fit guard_mem (by omega)
    (show (0 : Word).toNat % 2 = 0 by decide) rfl
    ⟨show 0x20000000 + (0x1000 + depth) ≤ 0x28000000 by omega,
      show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩
  have args {x : Word} (hit : Hits (0x28000008#64, spill) x) :
      0x28000000 ≤ x.toNat ∧ x.toNat < 0x30000000 := by
    have hit : (x - 0x28000008#64).toNat < spill := hit
    bv_omega
  have ready := start (rs := [(0x28000008#64, spill)] ++ boxCells (boxList n))
    (fun s mem x hit => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain rfl := List.mem_singleton.mp mem
        exact .inl (args hit)
      · exact .inr (.inl (boxCells_free (by omega) mem hit)))
    (boxCells_apart (by omega) spill words) cheap
  have free {x : Word} (hit : Hits (BitVec.ofNat 64 (0x0f001000 + (boxedInput limit b more).length),
      0x1000) x) := behind_free small' (x := x) (by simpa using hit)
  have other (w : Word) (k : Nat) (le : k ≤ 0x1000) (free : ∀ x, Hits (w, 0x1000) x →
      0x0f001000 ≤ x.toNat ∧ x.toNat < 0x10000000 ∧
        ¬(given (parts (boxedInput limit b more).toArray)).I x) := start
    (rs := [(0x28000008#64, spill), (w, k)] ++ boxCells (boxList n))
    (fun s mem x hit => by
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_pair.mp mem with rfl | rfl
        · exact .inl (args hit)
        · exact .inr (.inr (free x (lt_of_lt_of_le hit le)))
      · exact .inr (.inl (boxCells_free (by omega) mem hit)))
    (by
      obtain ⟨one, two⟩ := List.pairwise_cons.mp (boxCells_apart (n := n) (by omega) spill words)
      refine List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨fun x hit other => ?_, one⟩,
        List.pairwise_cons.mpr ⟨fun s mem x hit other => ?_, two⟩⟩
      · have := args hit
        have := free x (lt_of_lt_of_le other le)
        omega
      · have := free x (lt_of_lt_of_le hit le)
        have := boxCells_free (by omega) mem other
        omega) cheap
  have behind k (le : k ≤ 0x1000) := other _ k le fun _ => free
  have page k (le : k ≤ 0x1000) := other 0x0f800000#64 k le fun x hit => by
    have hit : (x - 0x0f800000#64).toNat < 0x1000 := hit
    have near : 0x0f800000 ≤ x.toNat ∧ x.toNat < 0x0f801000 := by bv_omega
    exact ⟨by omega, by omega, above_free (by omega)⟩
  have zero x (hit : Hits (BitVec.ofNat 64 (0x0f001000 + (boxedInput limit b more).length),
      0x1000) x) : (boxed (parts (boxedInput limit b more).toArray) n l).start x = 0 := by
    have out := free hit
    exact (ite_eq_right (by omega)).trans
      (Pinned.lookup_other (Bool.eq_false_iff.mpr out.2.2))
  generalize shape : boxed (parts (boxedInput limit b more).toArray) n l = S at *
  have held := Holds.extend (Holds.input_bytes small) extend
  have first := held.left
  have r1 := held.right
  have r2 := r1.right
  have r3 := r2.right
  have r4 := r3.right
  have box_length : (blockBox limit b).length = 104 := by
    simp [blockBox, sliceBytes_length]
  simp only [box_length, bigBytes_length, boxLinks_length, hn] at r1 r2 r3 r4
  replace r2 := r2.left
  have rest := r4.right
  replace r4 := r4.left
  replace r3 := r3.left
  rw [show 0x0f001000 + 104 + (32 + 8 * digits limit) = linksAt limit from sizes.symm]
    at r2 r3 r4 rest
  rw [← at_c] at r3 r4 rest
  rw [← rawsAt] at r4 rest
  rw [← restAt] at rest
  clear held
  have pins : Holds ⟨fun _ => True, S.start⟩ (0x1a000000 + 64 * 0) l := by
    refine ⟨by omega, fun j lt => ⟨trivial, ?_⟩⟩
    have at_ : (BitVec.ofNat 64 (0x1a000000 + 64 * 0 + j)).toNat = 0x1a000000 + j := by
      rw [BitVec.toNat_ofNat]
      omega
    dsimp only
    rw [← shape]
    dsimp only [boxed]
    rw [at_, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem lt, Option.getD_some]
  rw [← hl] at pins
  obtain ⟨items, all⟩ := boxes_rows (serve := serve)
    (fun x part => by rw [← shape]; exact .inr part) (by omega) b.txs.val 0 (linksAt limit) _ _
    (by omega) (by omega) (by rw [rawsAt]; omega) (by omega) pins (by rwa [hn])
    r3.bodies r4
  have data : S.data (0x0f001000#64) = BitVec.ofNat 64 (msgAt limit b) :=
    first.left.number (by decide) (by omega)
  have tail := first.right.right
  simp only [le_length, Nat.reduceAdd] at tail
  obtain ⟨links, slice⟩ := tail.left.slice (by omega) (by omega)
  have flag := tail.right.left.number (by decide) (by decide)
  simp only [sliceBytes_length, Nat.reduceAdd] at flag
  have libs p : SanityLibs (program serve) S sets p (· = p.toNat % 2 ^ 40) :=
    ⟨box.rt, box.blocks, box.sets, box.messages, box.tokens, box.big, box.hashes, box.clock p,
      Globals.extend (Model.globals small') extend, BtcdTypes.extend (types_loaded small') extend,
      MerkleTypes.extend (merkleTypes_loaded small') extend, extend.tables (tables_loaded small'),
      extend.globals (globals_loaded small'), ⟨show 0x5c73a2 % 1 = 0 by decide,
      show 0x5c73a2 + 256 ≤ 2 ^ 64 by decide, fun _ _ => trivial⟩,
      extend.opcodes (opcodes_loaded small')⟩
  have witness : WitnessLibs (program serve) S :=
    ⟨box.rt, box.blocks, box.messages, box.digest, box.sort, (libs 0).gl,
      WitnessMagic.extend (magic_loaded small') extend,
      (libs 0).types, (libs 0).types', Constant.extend (hashBytesType_constant small') extend,
      (libs 0).lengths⟩
  have null : ¬S.I 0#64 := by
    rw [← shape]
    exact fun own => own.elim null_free fun part => absurd part.1 (by decide)
  have ends := restAt_length limit b more
  refine ⟨S, _, boxList n, fun k one two thread => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, libs,
    ⟨(jumps_linked small').frozen frozen, (witness_linked small').frozen frozen,
      (merkle_linked small').frozen frozen, (sizes_linked small').frozen frozen⟩, witness,
    ⟨(jumps_linked small').frozen frozen, (work_linked small').frozen frozen,
      (header_linked small').frozen frozen, (context_linked small').frozen frozen,
      (checkpoint_linked small').frozen frozen, (time_linked small').frozen frozen,
      (block_linked small').frozen frozen, (witness_linked small').frozen frozen,
      (merkle_linked small').frozen frozen, (sizes_linked small').frozen frozen⟩,
    ⟨witness, BuilderTypes.extend (builderTypes_loaded small') extend, box.big,
      box.math, box.hashes, LogTypes.extend (logTypes_loaded small') extend,
      (libs 0).tables, (libs 0).globals, Constant.extend (weightLimit_constant small') extend,
      ⟨show 0x5d0d18 % 8 = 0 by decide, show 0x5d0d18 + 8 ≤ 2 ^ 64 by decide,
        fun _ _ => trivial⟩⟩, extend.logger (logger box.debug small'), null,
    ready, ends ▸ behind, page, fun s mem x hit => .inl ?_, ends ▸ zero, fun even k le => ?_,
    ⟨⟨show 0x28000008 % 8 = 0 by decide, show 0x28000008 + spill ≤ 2 ^ 64 by omega,
      fun _ _ => trivial⟩, show 0x28000008 + spill ≤ 2 ^ 64 by omega, fun i lt => ?_⟩,
    ⟨first.shown (by decide) (by omega), first.within (by omega), ?_, ?_, ?_, ?_, flag⟩, ?_, ?_,
    ⟨_, _, _, r1.left.big (by decide) less.le⟩, rest, _, small', extend, frozen⟩
  · rw [ite_eq_right one, ite_eq_right two, ite_eq_right thread]
  rotate_left 8
  · have := boxCells_free (n := n) (by omega) mem hit
    change x.toNat < 0x20000000
    omega
  · rw [ends] at even ⊢
    refine ⟨⟨?_, ?_, fun _ _ => trivial⟩, ?_, fun i lt =>
      (free (hits_offset (lt.trans_le le))).1⟩
    all_goals
      dsimp only
      rw [BitVec.toNat_ofNat]
      omega
  rotate_right 8
  · exact (jumps_linked small').frozen frozen
  · exact (sanity_linked small').frozen frozen
  · exact (sizes_linked small').frozen frozen
  · exact (merkle_linked small').frozen frozen
  · exact (sigOps_linked small').frozen frozen
  · exact (header_linked small').frozen frozen
  · exact (work_linked small').frozen frozen
  · exact (time_linked small').frozen frozen
  · change 0x0f001000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · exact tail.within (n := 25) (by simp [sliceBytes_length])
  · rw [data]
    exact r3.block b (by omega)
  · exact slice
  · change Pointers (program serve) S _ (S.data (BitVec.ofNat 64 (0x0f001000 + 72))) _
    rw [links]
    exact items
  · intro i lt
    have := (all i lt).1
    rw [BitVec.ofNat_add] at this
    change _ = some (S.data (S.data (BitVec.ofNat 64 (0x0f001000 + 72)) + _))
    rw [links, this, boxList, List.getElem?_map, List.getElem?_range (by omega), Nat.zero_add]
    rfl
  · refine List.forall₂_iff_get.mpr ⟨by simp [boxList, hn], fun i lt lt' => ?_⟩
    have zero := (all i lt').2
    simp only [boxList, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rw [Nat.zero_add] at zero
    exact ⟨.inl (zero 0 (by decide)), .inl (zero 1 (by decide)), .inl (zero 2 (by decide))⟩

/-- The same for the simple program. -/
theorem exists_boxed (b : BtcLean.Block) (limit : Nat) (less : limit < 2 ^ 256)
    (more : List (BitVec 8)) (few : b.txs.val.length ≤ 0x1000)
    (small : (boxedInput limit b more).length ≤ 0x100000) (q : Nat → Word)
    {spill depth cost : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : cost ≤ 0x8000000) :
    ∃ (S : Given) (r : Nat → Word) (bs : List Word),
      (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 27 → r k = q k) ∧
      BoxedCall S r bs b 0x0f001000#64 0x0f001068#64 limit (restAt limit b) more spill depth
        cost :=
  exists_boxed_in simple_box b limit less more few small q words deep cheap

end BtcLean.Impl.ISA.RV64.Chain.Model
