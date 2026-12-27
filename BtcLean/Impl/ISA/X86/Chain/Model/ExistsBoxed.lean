import BtcLean.Impl.ISA.RV64.Chain.Model.BoxedLayout
import BtcLean.Impl.ISA.RV64.Chain.Model.ExtendTables
import BtcLean.Impl.ISA.X86.Chain.Go.Inputs
import BtcLean.Impl.ISA.X86.Chain.Model.Boxed
import BtcLean.Impl.ISA.X86.Chain.Model.BoxedCall
import BtcLean.Impl.ISA.X86.Chain.Model.ExistsCall
import BtcLean.Impl.ISA.X86.Chain.Model.MoreInputs
import BtcLean.Impl.ISA.X86.Chain.Model.NearBlock

/-!
  # A btcutil.Block in the memory of the simple program on x86-64

  Checked claims:
  * `exists_boxed`: for each block of moderate size there is a memory with this
    block, its btcutil.Tx structures with empty caches, a limit and any other
    inputs, from which a function can start.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (Holds access boxBodies boxBodies_length boxCells_apart
  boxCells_free boxList boxed boxedInput boxedInput_length boxed_data boxed_extend boxed_frozen
  boxed_layout boxed_pins first msgAt rawsAt restAt)
open BtcLean.Impl.ISA.RV64.Go (Given boxCells)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

private theorem other_register {q : Nat → Word} {k : Nat} (other : k ∉ fixedRegisters) :
    (if k = 4 then 0x28000000#64 else if k = 14 then 0x0f000000#64 else
      if k = 46 ∨ k = 47 ∨ k = 48 then 0#64 else q k) = q k := by
  simp only [fixedRegisters, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
  rw [ite_eq_right other.1, ite_eq_right other.2.1, ite_eq_right (by tauto)]

/-- There is a memory with these inputs. -/
theorem exists_boxed (b : BtcLean.Block) (limit : Nat) (less : limit < 2 ^ 256)
    (more : List (BitVec 8)) (few : b.txs.val.length ≤ 0x1000)
    (small : (boxedInput limit b more).length ≤ 0x100000) (q : Nat → Word)
    {spill depth cost : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : cost ≤ 0x8000000) :
    ∃ (S : Given) (r : Nat → Word) (bs : List Word),
      (∀ k, k ∉ fixedRegisters → r k = q k) ∧
      BoxedCall S r bs b 0x0f001000#64 0x0f001068#64 limit (restAt limit b) more spill depth
        cost := by
  have small' : (boxedInput limit b more).toArray.size ≤ 0x100000 := by simpa using small
  have fit := images_fit small'
  have ends := boxedInput_length limit b more
  generalize hl : boxBodies (msgAt limit b + 128 + 8 * b.txs.val.length) (rawsAt limit b)
    b.txs.val = l
  have size : l.length = 64 * b.txs.val.length := by rw [← hl, boxBodies_length]
  have pins := boxed_pins (parts := parts (boxedInput limit b more).toArray)
    (n := b.txs.val.length) (l := l) (by omega) size
  generalize hn : b.txs.val.length = n at few pins size
  have frozen : Frozen (user access) (first (parts (boxedInput limit b more).toArray))
      (boxed (parts (boxedInput limit b more).toArray) n l).start := fun x fixed => by
    by_cases low : 0x1a000000 ≤ x.toNat
    · have far : 2 ^ 47 ≤ x.toNat := Nat.le_of_not_lt fun near => fixed ⟨near, by
        change 0x0f001000 ≤ x.toNat
        omega⟩
      refine (ite_eq_left low).trans ?_
      rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact (start_zero fit (by omega)).symm
    · exact ite_eq_right low
  have extend := (boxed_extend (n := n) (l := l) fit).extends
  have low x (own : (boxed (parts (boxedInput limit b more).toArray) n l).I x) :=
    boxed_near (fun _ => inputs_low small') (by omega) own
  have start {rs} := boxed_ready (rs := rs) (serve := fun pc => (table.lookup pc).getD id)
    (n := n) (l := l)
    (r := fun k => if k = 4 then 0x28000000#64 else if k = 14 then 0x0f000000#64 else
      if k = 46 ∨ k = 47 ∨ k = 48 then 0#64 else q k) (depth := 0x1000 + depth)
    (cost := cost) fit guard_mem (by omega) size (show (0#64).getLsbD 0 = false by decide)
    ⟨rfl, rfl⟩ rfl
    ⟨show 0x20000000 + (0x1000 + depth) ≤ 0x28000000 by omega,
      show 0x28000000 + 8 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩
  have args {x : Word} (hit : Hits (0x28000008#64, spill) x) :
      0x28000000 + 8 ≤ x.toNat ∧ x.toNat < 0x30000000 := by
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
  have behind k (le : k ≤ 0x1000) := start (rs := [(0x28000008#64, spill),
      (BitVec.ofNat 64 (0x0f001000 + (boxedInput limit b more).length), k)] ++ boxCells (boxList n))
    (fun s mem x hit => by
      rcases List.mem_append.mp mem with mem | mem
      · rcases List.mem_pair.mp mem with rfl | rfl
        · exact .inl (args hit)
        · exact .inr (.inr (free (lt_of_lt_of_le hit le)))
      · exact .inr (.inl (boxCells_free (by omega) mem hit)))
    (by
      obtain ⟨one, two⟩ := List.pairwise_cons.mp (boxCells_apart (n := n) (by omega) spill words)
      refine List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨fun x hit other => ?_, one⟩,
        List.pairwise_cons.mpr ⟨fun s mem x hit other => ?_, two⟩⟩
      · have := args hit
        have := free (lt_of_lt_of_le other le)
        omega
      · have := free (lt_of_lt_of_le hit le)
        have := boxCells_free (by omega) mem other
        omega) cheap
  have zero x (hit : Hits (BitVec.ofNat 64 (0x0f001000 + (boxedInput limit b more).length),
      0x1000) x) : (boxed (parts (boxedInput limit b more).toArray) n l).start x = 0 := by
    have out := free hit
    exact (ite_eq_right (by omega)).trans
      (Pinned.lookup_other (Bool.eq_false_iff.mpr out.2.2))
  have null : ¬(boxed (parts (boxedInput limit b more).toArray) n l).I 0#64 := fun own =>
    own.elim null_free fun part => absurd part.1 (by decide)
  have part x (own : RV64.Chain.Model.BoxPart n x) :
      (boxed (parts (boxedInput limit b more).toArray) n l).I x := .inr own
  have held := (input_holds small).extend (boxed_extend (n := n) (l := l) fit)
  have code := (sanity_linked (serve := fun pc => (table.lookup pc).getD id) small')
  have code' := (context_linked (serve := fun pc => (table.lookup pc).getD id) small')
  generalize boxed (parts (boxedInput limit b more).toArray) n l = S at *
  have near : Near S := fun x own => (low x own).trans (by decide)
  obtain ⟨data, even, msg⟩ := boxed_data held small
  obtain ⟨box, links, caches, max, rest⟩ := boxed_layout (serve := fun _ t => t) less (by omega)
    small held (hn ▸ part) (by rwa [hl])
  have libs p : SanityLibs simple S sets p (· = p.toNat % 2 ^ 40) :=
    ⟨simple_runtime, simple_blockLibrary, simple_setLibrary, simple_messageLibrary,
      simple_tokenLibrary, simple_bigLibrary, simple_hashLibrary, simple_clock p,
      blockGlobals_more extend (blockGlobals_loaded small'),
      types_more extend (types_loaded small'), merkleTypes_more extend (merkleTypes_loaded small'),
      tables_more extend (tables_loaded small'), globals_more extend (globals_loaded small'),
      opcodes_more extend (opcodes_loaded small')⟩
  have witness : WitnessLibs simple S :=
    ⟨simple_runtime, simple_blockLibrary, simple_messageLibrary, simple_digestLibrary,
      simple_sortLibrary, (libs 0).gl, magic_more extend (magic_loaded small'),
      (libs 0).types, (libs 0).types', extend.constant (hashBytesType_loaded small')⟩
  refine ⟨S, fun k => if k = 4 then 0x28000000#64 else if k = 14 then 0x0f000000#64 else
      if k = 46 ∨ k = 47 ∨ k = 48 then 0#64 else q k, boxList n, fun k other => ?_,
    ⟨code.sanity.frozen frozen, code.sizes.frozen frozen, code.merkle.frozen frozen,
      code.sigOps.frozen frozen, code.header.frozen frozen, code.work.frozen frozen,
      code.time.frozen frozen⟩, libs,
    ⟨code'.work.frozen frozen, code'.header.frozen frozen, code'.context.frozen frozen,
      code'.points.frozen frozen, code'.time.frozen frozen, code'.block.frozen frozen,
      code'.witness.frozen frozen, code'.merkle.frozen frozen, code'.sizes.frozen frozen⟩,
    ⟨witness, builderTypes_more extend (builderTypes_loaded small'), simple_bigLibrary,
      simple_bigArithmetic, simple_hashLibrary, logTypes_more extend (logTypes_loaded small'),
      (libs 0).tables, (libs 0).globals⟩, logger_more extend (logger rfl small'), null, low,
    ready, ends ▸ behind, ends ▸ zero, fun even k le => ?_,
    (low_small ?_).owned ⟨⟨show 0x28000008 % 8 = 0 by decide, ?_, fun _ _ => trivial⟩, ?_,
      fun i lt => ?_⟩,
    ⟨?_, box.own, box.own', ?_, box.count, near_boxes low box.txs, box.complete⟩, hn ▸ links,
    ?_, ?_, rest⟩
  · exact other_register other
  · rw [ends] at even ⊢
    refine Low.owned (fun x hit => ?_) ⟨⟨?_, ?_, fun _ _ => trivial⟩, ?_, fun i lt =>
      (free (hits_offset (lt.trans_le le))).1⟩
    · have := (free (lt_of_lt_of_le hit le)).2.1
      change x.toNat < 2 ^ 47
      omega
    all_goals
      dsimp only
      rw [BitVec.toNat_ofNat]
      omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x0f001000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · exact (low_small (by decide)).shown box.shown
  · rw [data]
    exact holds_block msg even near
  · refine hn ▸ caches.imp fun _ _ h => ⟨?_, ?_, ?_⟩
    · exact h.id.imp id fun ⟨_, mem, _⟩ => by cases mem
    · exact h.wid.imp id fun ⟨_, mem, _⟩ => by cases mem
    · exact h.flag.imp id fun ⟨_, mem, _⟩ => by cases mem
  · obtain ⟨d, len, cap, big⟩ := max
    exact ⟨d, len, cap, near_big near big⟩

end BtcLean.Impl.ISA.X86.Chain.Model
