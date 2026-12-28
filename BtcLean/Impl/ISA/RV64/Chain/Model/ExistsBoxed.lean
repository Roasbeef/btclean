import BtcLean.Impl.ISA.RV64.Chain.Model.BoxLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.BoxedCall
import BtcLean.Impl.ISA.RV64.Chain.Model.BoxedLayout
import BtcLean.Impl.ISA.RV64.Chain.Model.ExtendTables

/-!
  # A btcutil.Block in the memory of the simple program

  Checked claims:
  * `exists_boxed_in`, `exists_boxed`: for each block of moderate size there is a memory with this
    block, its btcutil.Tx structures with empty caches, a limit and any other
    inputs, from which a function can start.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide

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
  have ends := boxedInput_length limit b more
  generalize hl : boxBodies (msgAt limit b + 128 + 8 * b.txs.val.length) (rawsAt limit b)
    b.txs.val = l
  have pins := boxed_pins (parts := parts (boxedInput limit b more).toArray)
    (n := b.txs.val.length) (l := l) (by omega) (by rw [← hl, boxBodies_length])
  generalize hn : b.txs.val.length = n at few pins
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
  obtain ⟨block, links, caches, max, rest⟩ := boxed_layout
    (serve := serve) less (by omega) small held
    (fun x part => by rw [← shape]; exact .inr (hn ▸ part)) (by rwa [hl])
  have libs p : SanityLibs (program serve) S sets p (· = p.toNat % 2 ^ 40) :=
    ⟨box.rt, box.blocks, box.sets, box.messages, box.tokens, box.big, box.hashes, box.clock p,
      Globals.extend (Model.globals small') extend, BtcdTypes.extend (types_loaded small') extend,
      MerkleTypes.extend (merkleTypes_loaded small') extend, extend.tables (tables_loaded small'),
      extend.globals (globals_loaded small'), ⟨show 0x5d95e6 % 1 = 0 by decide,
      show 0x5d95e6 + 256 ≤ 2 ^ 64 by decide, fun _ _ => trivial⟩,
      extend.opcodes (opcodes_loaded small')⟩
  have witness : WitnessLibs (program serve) S :=
    ⟨box.rt, box.blocks, box.messages, box.digest, box.sort, (libs 0).gl,
      WitnessMagic.extend (magic_loaded small') extend,
      (libs 0).types, (libs 0).types', Constant.extend (hashBytesType_constant small') extend,
      (libs 0).lengths⟩
  have null : ¬S.I 0#64 := by
    rw [← shape]
    exact fun own => own.elim null_free fun part => absurd part.1 (by decide)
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
      ⟨show 0x5e2f98 % 8 = 0 by decide, show 0x5e2f98 + 8 ≤ 2 ^ 64 by decide,
        fun _ _ => trivial⟩⟩, extend.logger (logger box.debug small'), null,
    ready, ends ▸ behind, page, fun s mem x hit => .inl ?_, ends ▸ zero, fun even k le => ?_,
    ⟨⟨show 0x28000008 % 8 = 0 by decide, show 0x28000008 + spill ≤ 2 ^ 64 by omega,
      fun _ _ => trivial⟩, show 0x28000008 + spill ≤ 2 ^ 64 by omega, fun i lt => ?_⟩,
    block, hn ▸ links, hn ▸ caches, max, rest, _, small', extend, frozen⟩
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
