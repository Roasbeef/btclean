import BtcLean.Impl.ISA.RV64.Chain.BtcdCalcWork
import BtcLean.Impl.ISA.RV64.Chain.BtcdLinkNode
import BtcLean.Impl.ISA.RV64.Chain.Go.FieldWords
import BtcLean.Impl.ISA.RV64.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.InitParts
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # btcd's initBlockNode on RV64

  btcd keeps one node for each block that it knows. initBlockNode fills in a
  new one: the hash and the fields of the header, the height, the pointers to
  the parent and to an older ancestor, and the total work of the chain.

  Checked claims:
  * `leads_initNode`: for each header and each valid chain of parents, the
    object is the node of the new block on top of that chain. In particular the
    total work is the sum of the work of all blocks.
  * `leads_initNew`: the same as a longer chain in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h : BlockHeader}
  {l : List BlockHeader}

private theorem unix_word (n : Nat) :
    18446744011573954816#64 + BitVec.ofNat 64 (n + epoch) = BitVec.ofNat 64 n := by
  rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc,
    show 18446744011573954816#64 + BitVec.ofNat 64 epoch = 0#64 from rfl, BitVec.zero_add]

set_option maxRecDepth 65536 in
/-- initBlockNode makes the node of a new block. The object at X10 has zeros
or old data, X11 points to the header and X12 to the node of the parent. -/
theorem leads_initNode (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (hashes : HashLibrary G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (work : Linked G.p BtcdWorkRV64.image m) (code : Linked G.p BtcdHeaderRV64.image m)
    (types : BtcdTypes S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10, 120)] [] (G.deep + 128 + 72 + 256)
      (10 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (obj : Owned G.p.readable G.p.writable 8 (r 10, 120))
    (head : HeaderAt G S (r 11) h) (parent : ChainAt G S (r 12) l) (low : l.length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64InitNodeBase, r, m⟩
      (Returned G ⟨btcdRV64InitNodeBase, r, m⟩ [(r 2 + 8#64, 24), (r 10, 120)] (10 * G.fee)
        fun _ heap => NewNode G S m heap (r 10) (r 12) l h) := by
  have flag := rt.flag
  have parts := init_parts code
  have shown := head.shown
  have own := head.own
  have nanos := head.nanos
  have seconds := head.time
  have bits := head.bits
  have version := head.version
  have nonce := head.nonce
  have type : Within S.I (0x56e900#64, 48) := types.blockNode.own
  have size : readLE S.start 0x56e900#64 8 = 120#64 := types.blockNode.read 0 8 120 (by decide)
  go_start 256
  go_run
  go_call hashes.headerHash _ _ _ h with q heap hash
  · simp only [readMemory]
    decide
  · simpa only [readMemory] using head
  change Symbolic.Bytes _ _ h.hash.bytes at hash
  go_run 10
  go_copy heap
  replace hash := hash.copy h.hash.2.le copy
  clear copy
  go_run 92
  go_copy heap
  replace hash := hash.copy h.hash.2.le copy
  clear copy
  go_run
  go_call leads_calcWork rt big math jumps work types globals with q heap
    ⟨d, len, cap, fresh, fresh', sum, slice, apart, value, few⟩
  rw [bitsOf_ofNat] at value
  replace hash : Symbolic.Bytes heap (r 2 + 18446744073709551408#64) h.hash.bytes :=
    hash.same h.hash.2 (by region)
  go_run 118
  go_copy heap
  replace hash : Symbolic.Bytes heap (r 2 + 18446744073709551496#64) h.hash.bytes :=
    (hash.same h.hash.2 (by region)).copy h.hash.2.le copy
  clear copy
  go_run 52
  go_copy heap
  have root : Symbolic.Bytes heap (r 2 + 18446744073709551560#64) h.merkleRoot.bytes := by
    refine Bytes.copy ?_ h.merkleRoot.2.le copy
    exact head.root.bytes (now.stores (by region)).world.still
  replace hash : Symbolic.Bytes heap (r 2 + 18446744073709551496#64) h.hash.bytes :=
    hash.same h.hash.2 (by region)
  clear copy
  go_run
  have node : NodeWords heap (r 2 + 18446744073709551480#64) 0#64 0#64 (q 10) 0 h := by
    constructor
    all_goals try simp only [readMemory, BitVec.add_assoc, addLiterals]
    · exact hash
    · rfl
    · exact signed_word h.version
    · exact word_word h.bits
    · exact word_word h.nonce
    · exact unix_word _
    · exact root
    · rfl
  replace value : Big heap (q 10) d len cap (blockProof h.bits) :=
    value.same (by region) (by region)
  refine leads_branch (fun off => ?_) fun on => ?_
  rotate_left
  · go_run
    go_call rt.barrierMove _ _ _ 120 with u heap ⟨⟩
    replace node := node.same (heap := heap) (by region)
    replace value := value.same (heap := heap) (by region) (by region)
    go_run 124
    refine leads_have (fun heap => NodeWords heap (r 10) 0#64 0#64 (q 10) 0 h ∧
        Big heap (q 10) d len cap (blockProof h.bits))
      ⟨node.copy (copy_words (n := 15) fun k lt => ?_), value.same (by region) (by region)⟩
      fun ⟨node, value⟩ => ?_
    · interval_cases k
      all_goals simp only [readMemory, Nat.reduceMul, BitVec.add_assoc, addLiterals,
        BitVec.add_zero]
    go_meet 0x2dce3e [11 ↦ r 10] with u heap
    refine leads_linkNode rt math jumps code ?_ ?_ spill obj sum slice ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (node.same (by region)) (value.same (by region) (by region)) few
      parent low
    · go_state
    all_goals first
      | with_reducible assumption
      | region
      | simp only [readMemory]
  · go_run 124
    refine leads_have (fun heap => NodeWords heap (r 10) 0#64 0#64 (q 10) 0 h ∧
        Big heap (q 10) d len cap (blockProof h.bits))
      ⟨node.copy (copy_words (n := 15) fun k lt => ?_), value.same (by region) (by region)⟩
      fun ⟨node, value⟩ => ?_
    · interval_cases k
      all_goals simp only [readMemory, Nat.reduceMul, BitVec.add_assoc, addLiterals,
        BitVec.add_zero]
    go_meet 0x2dce3e [11 ↦ r 10] with u heap
    refine leads_linkNode rt math jumps code ?_ ?_ spill obj sum slice ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (node.same (by region)) (value.same (by region) (by region)) few
      parent low
    · go_state
    all_goals first
      | with_reducible assumption
      | region
      | simp only [readMemory]

/-- The new node is the last block of a chain once no function changes it any more. -/
theorem leads_initNew (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (hashes : HashLibrary G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (work : Linked G.p BtcdWorkRV64.image m) (code : Linked G.p BtcdHeaderRV64.image m)
    (types : BtcdTypes S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10, 120)] [] (G.deep + 128 + 72 + 256)
      (10 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (obj : Owned G.p.readable G.p.writable 8 (r 10, 120))
    (head : HeaderAt G S (r 11) h) (parent : ChainAt G S (r 12) l) (low : l.length + 1 < 2 ^ 31)
    (some : r 10 ≠ 0#64) :
    Leads G.p G.lib ⟨btcdRV64InitNodeBase, r, m⟩
      (Returned G ⟨btcdRV64InitNodeBase, r, m⟩ [(r 2 + 8#64, 24), (r 10, 120)] (10 * G.fee)
        fun _ heap => ∃ w d cap, Fresh G m heap [] (w, 32) ∧ Fresh G m heap [] (d, 8 * cap) ∧
          ChainAt G (S.keep heap [(r 10, 112), (w, 32), (d, 8 * cap)]) (r 10) (h :: l) ∧
          readLE heap (r 10) 8 = r 12 ∧ Symbolic.Bytes heap (r 10 + 16#64) h.hash.bytes) := by
  refine (leads_initNode rt big math hashes jumps work code types globals ready spill obj head
    parent low).mono fun t back => { back with out := ?_ }
  obtain ⟨w, d, cap, one, two, chain⟩ :=
    back.out.chain (ready.still back) parent some obj.toShown low
  obtain ⟨_, _, _, _, _, words, _⟩ := id back.out
  exact ⟨w, d, cap, one, two, chain, words.parent, words.hash⟩

end BtcLean.Impl.ISA.RV64.Chain
